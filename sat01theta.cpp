/*****************************************************************************
!!  sat01theta: matrix-free Lovasz theta / Schrijver theta' refuter,        !!
!!  optimal-jam analyzer (--jam), and optional theta'-pruned search.        !!
*****************************************************************************/

#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <chrono>
#include <exception>
#include <string>
#include <utility>
#include <vector>

#include "sat01.h"
#include "theta_refute.h"

using namespace std;

static double sec_since(chrono::steady_clock::time_point t0) {
  return chrono::duration<double>(chrono::steady_clock::now() - t0).count();
}

// Legacy degree branching, with optional theta'-marginal guidance
static int guess_weight(const Sat01& sat01, int v) {
  int weight = 0;
  for(int k : sat01.vars[v].foes.ones()) weight -= (int)sat01.vars[k].equations.size();
  return weight;
}

static int choose_guess(const Sat01& sat01, const vector<double>* marginals, bool guide) {
  if(guide && marginals && marginals->size() == sat01.vars.size()) {
    // Pick variable with largest marginal p_i = m * X_ii / w_i (tie-break by degree)
    int best = 0;
    for(int v = 1; v < (int)sat01.vars.size(); ++v) {
      if((*marginals)[v] > (*marginals)[best] + 1e-9 ||
         (fabs((*marginals)[v] - (*marginals)[best]) <= 1e-9 &&
          sat01.vars[v].equations.size() > sat01.vars[best].equations.size()))
        best = v;
    }
    return best;
  }
  int best = 0;
  int best_weight = -2147483647;
  for(int v = 1; v < (int)sat01.vars.size(); ++v) {
    size_t size = sat01.vars[v].equations.size();
    size_t best_size = sat01.vars[best].equations.size();
    if(size > best_size) {
      best = v;
      best_weight = -2147483647;
    } else if(size == best_size) {
      if(best_weight == -2147483647) best_weight = guess_weight(sat01, best);
      int weight = guess_weight(sat01, v);
      if(weight > best_weight) {
        best = v;
        best_weight = weight;
      }
    }
  }
  return best;
}

// Backtracking search with theta/theta' pruning up to depth <= max_prune_depth
static bool solve_with_theta(Sat01& sat01, const RefuteOptions& opts,
                             int max_prune_depth, bool guide,
                             int& n_guess, int& max_depth, int& n_pruned,
                             double& theta_sec) {
  int depth = 0;
  max_depth = n_guess = n_pruned = 0;
  theta_sec = 0.0;
  vector<pair<Sat01, int>> open;

  auto check_prune = [&](const Sat01& st, vector<double>& margs) -> bool {
    margs.clear();
    if(depth > max_prune_depth) return false;
    RefuteResult rr = theta_refute(st, opts);
    theta_sec += rr.setup_sec + rr.admm_sec;
    margs = std::move(rr.marginals);
    if(rr.status == RefuteStatus::Refuted) {
      ++n_pruned;
      return true;
    }
    return false;
  };

  vector<double> margs;
  if(check_prune(sat01, margs)) return false;

  for(;;) {
    int guess = choose_guess(sat01, &margs, guide);
    ++n_guess;
    open.emplace_back(sat01, guess);
    if(++depth > max_depth) max_depth = depth;
    Status status = sat01.assign(guess, Value::True);
    if(status == Status::open && check_prune(sat01, margs))
      status = Status::contradiction;
    while(status == Status::contradiction && depth) {
      sat01 = std::move(open.back().first);
      int v = open.back().second;
      open.pop_back();
      --depth;
      status = sat01.assign(v, Value::False);
      if(status == Status::open && check_prune(sat01, margs))
        status = Status::contradiction;
    }
    if(status != Status::open) return status == Status::solved;
  }
}

int main(int argc, char** argv) {
  RefuteOptions opts;
  bool light = false;
  bool do_search = false;
  bool guide = false;
  int prune_depth = 0;
  const char* name = nullptr;

  for(int a = 1; a < argc; ++a) {
    if(!strcmp(argv[a], "-l")) light = true;
    else if(!strcmp(argv[a], "-t")) opts.schrijver = false;
    else if(!strcmp(argv[a], "-v")) opts.verbose = true;
    else if(!strcmp(argv[a], "-s")) do_search = true;
    else if(!strcmp(argv[a], "-g")) guide = true;
    else if(!strcmp(argv[a], "--jam")) {
      opts.logdet_gamma = 1e-10;
      opts.logdet_eps = 1e-7;
      opts.pres_tol = 1e-8;
      if(opts.max_iter == 2000) opts.max_iter = 6000;
    }
    else if(!strcmp(argv[a], "--gamma") && a + 1 < argc) opts.logdet_gamma = atof(argv[++a]);
    else if(!strcmp(argv[a], "--eps") && a + 1 < argc) opts.logdet_eps = atof(argv[++a]);
    else if(!strcmp(argv[a], "--ptol") && a + 1 < argc) opts.pres_tol = atof(argv[++a]);
    else if(!strcmp(argv[a], "--dump") && a + 1 < argc) opts.dump_prefix = argv[++a];
    else if(!strcmp(argv[a], "-i") && a + 1 < argc) opts.max_iter = atoi(argv[++a]);
    else if(!strcmp(argv[a], "-a") && a + 1 < argc) opts.alpha = atof(argv[++a]);
    else if(!strcmp(argv[a], "-p") && a + 1 < argc) opts.polish_iter = atoi(argv[++a]);
    else if(!strcmp(argv[a], "-c") && a + 1 < argc) opts.check_every = atoi(argv[++a]);
    else if(!strcmp(argv[a], "-d") && a + 1 < argc) { do_search = true; prune_depth = atoi(argv[++a]); }
    else name = argv[a];
  }
  if(!name) {
    puts("Syntax: sat01theta [-l] [-t] [-i MAXIT] [-a ALPHA] [-p POLISH] [-v]\n"
         "                   [--jam | --gamma G --eps E] [--ptol TOL] [--dump PREFIX]\n"
         "                   [-s [-d PRUNE_DEPTH] [-g]] <sat01_file>\n"
         "  -l        light preprocessing (default: full propagation)\n"
         "  -t        Lovasz theta (default: Schrijver theta', X >= 0 on edges)\n"
         "  -i        max ADMM iterations (default 2000; 6000 with --jam)\n"
         "  -a        ADMM over-relaxation alpha (default 1.85)\n"
         "  -p        polish iterations after first lmin_U > 0 (default 50)\n"
         "  --jam     log-det barrier mode (gamma=1e-10, eps=1e-7) for dim R* and W\n"
         "  --dump    export B, Y, W, foes, active edges and names to PREFIX.{bin,meta}\n"
         "  -s        run backtracking search with theta/theta' pruning up to depth -d\n"
         "  -g        guide search branching by primal theta/theta' marginals");
    return 1;
  }

  Sat01 sat01;
  try {
    sat01.load_bin(name);
  }
  catch(const exception& err) {
    fprintf(stderr, "ERROR: %s\n", err.what());
    return 1;
  }

  chrono::steady_clock::time_point t0 = chrono::steady_clock::now();
  Status status = light ? sat01.light_preprocess() : sat01.preprocess();
  double prop_sec = sec_since(t0);
  const char* mode = opts.schrijver ? "theta'" : "theta";
  const char* prep = light ? "light" : "full";

  if(status != Status::open) {
    printf("RESULT %s prep=%s mode=%s decided=%s prop=%.3fs\n",
           name, prep, mode, status == Status::solved ? "sat" : "unsat", prop_sec);
    return 0;
  }

  if(do_search) {
    chrono::steady_clock::time_point ts = chrono::steady_clock::now();
    int n_guess = 0, max_depth = 0, n_pruned = 0;
    double theta_sec = 0.0;
    bool sat = solve_with_theta(sat01, opts, prune_depth, guide,
                                n_guess, max_depth, n_pruned, theta_sec);
    double total_sec = sec_since(ts);
    printf("SEARCH %s prep=%s mode=%s depth<=%d guide=%d answer=%s guesses=%d "
           "max_depth=%d pruned=%d prop=%.3fs theta=%.3fs total=%.3fs\n",
           name, prep, mode, prune_depth, (int)guide, sat ? "sat" : "unsat",
           n_guess, max_depth, n_pruned, prop_sec, theta_sec, total_sec);
    return 0;
  }

  RefuteResult r = theta_refute(sat01, opts);
  const char* st = r.status == RefuteStatus::Refuted ? "REFUTED" :
                   (r.status == RefuteStatus::Feasible ? "FEASIBLE" : "MAXIT");
  int dead = 0;
  for(double p : r.marginals) if(p < 1e-4) ++dead;
  if(opts.logdet_gamma > 0.0) {
    printf("RESULT %s prep=%s mode=%s n=%d m=%d d=%d status=%s it=%d rank=%d "
           "r_pos=%d w_hi=%d dead=%d pres=%.2e dres=%.2e lmin=%.2e lmax=%.9f "
           "gap=%.3e setup=%.3fs admm=%.3fs prop=%.3fs\n",
           name, prep, mode, r.n, r.m, r.d, st, r.iters, r.rank,
           r.rank_pos, r.dual_rank, dead, r.pres, r.dres, r.lmin_U,
           r.cert_lmax, (double)r.m - r.cert_lmax, r.setup_sec, r.admm_sec, prop_sec);
  } else {
    printf("RESULT %s prep=%s mode=%s n=%d m=%d d=%d status=%s it=%d rank=%d "
           "dead=%d pres=%.2e lmin=%.2e lmax=%.9f gap=%.3e setup=%.3fs admm=%.3fs prop=%.3fs\n",
           name, prep, mode, r.n, r.m, r.d, st, r.iters, r.rank, dead,
           r.pres, r.lmin_U, r.cert_lmax, (double)r.m - r.cert_lmax,
           r.setup_sec, r.admm_sec, prop_sec);
  }
  return 0;
}
