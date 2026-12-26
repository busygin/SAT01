/*****************************************************************************
!!  SAT01 solver: the search                                                !!
!!  Copyright (c) Stanislav Busygin, 1998-2017. All rights reserved.        !!
!!                                                                          !!
!! This software is distributed AS IS. NO WARRANTY is expressed or implied. !!
!! The author grants a permission for everyone to use and distribute this   !!
!! software free of charge for research and educational purposes.           !!
*****************************************************************************/

#include <limits.h>
#include <math.h>
#include <algorithm>
#include <string>
#include <utility>
#include <vector>

#include "sat01.h"

using namespace std;

// foe_weight() is the total equation count of all foes of variable v
static int foe_weight(const Sat01& sat01, int v) {
  int weight = 0;
  for(int k : sat01.vars[v].foes.ones()) weight += (int)sat01.vars[k].equations.size();
  return weight;
}

// guess_weight() ranks the variables in equally many equations: the fewer
// equations the foes of a variable are in, the better (original v4.1)
static int guess_weight(const Sat01& sat01, int v) {
  return -foe_weight(sat01, v);
}

// Legacy v4.1 branching: max |eq(v)|, tie-break min foe_weight
static int choose_degree(const Sat01& sat01) {
  int best = 0;
  int best_weight = INT_MIN;  // not computed yet
  for(int v = 1; v < (int)sat01.vars.size(); ++v) {
    size_t size = sat01.vars[v].equations.size();
    size_t best_size = sat01.vars[best].equations.size();
    if(size > best_size) {
      best = v;
      best_weight = INT_MIN;
    } else if(size == best_size) {
      if(best_weight == INT_MIN) best_weight = guess_weight(sat01, best);
      int weight = guess_weight(sat01, v);
      if(weight > best_weight) {
        best = v;
        best_weight = weight;
      }
    }
  }
  return best;
}

// MRV (Minimum Remaining Values): restrict to variables in minimum-size
// equations; tie-break by max |eq(v)|, then fail_first ? max : min foe_weight.
static int choose_mrv(const Sat01& sat01, bool fail_first) {
  int min_sz = INT_MAX;
  for(const Equation& equ : sat01.equs)
    if((int)equ.vars.size() < min_sz) min_sz = (int)equ.vars.size();
  int n = (int)sat01.vars.size();
  vector<char> in_min(n, 0);
  for(const Equation& equ : sat01.equs)
    if((int)equ.vars.size() == min_sz)
      for(int v : equ.vars) in_min[v] = 1;

  int best = -1;
  size_t best_deg = 0;
  int best_w = INT_MIN;
  for(int v = 0; v < n; ++v) {
    if(!in_min[v]) continue;
    size_t deg = sat01.vars[v].equations.size();
    if(best < 0 || deg > best_deg) {
      best = v;
      best_deg = deg;
      best_w = INT_MIN;
    } else if(deg == best_deg) {
      if(best_w == INT_MIN) best_w = fail_first ? foe_weight(sat01, best) : -foe_weight(sat01, best);
      int w = fail_first ? foe_weight(sat01, v) : -foe_weight(sat01, v);
      if(w > best_w) {
        best = v;
        best_w = w;
      }
    }
  }
  return best >= 0 ? best : 0;
}

// Balanced equation selection (Freeman-Heule product rule): among equations
// minimizing |e| / wdeg(e) (or min |e| when act == nullptr), pick the equation
// maximizing sum_{u in e} log(1 + foe_weight(u)), then pick the variable in e
// with largest (|eq(v)|, foe_weight(v)).
static int choose_equation_var(const Sat01& sat01, const vector<double>* act) {
  int n = (int)sat01.vars.size();
  vector<int> fw(n, -1);
  auto get_fw = [&](int v) -> int {
    if(fw[v] < 0) fw[v] = foe_weight(sat01, v);
    return fw[v];
  };

  int best_e = 0;
  double best_ratio = 1e300;
  double best_prod = -1.0;

  if(act == nullptr) {
    int min_sz = INT_MAX;
    for(const Equation& equ : sat01.equs)
      if((int)equ.vars.size() < min_sz) min_sz = (int)equ.vars.size();
    for(int e = 0; e < (int)sat01.equs.size(); ++e) {
      const vector<int>& ev = sat01.equs[e].vars;
      if((int)ev.size() != min_sz) continue;
      double prod = 0.0;
      for(int u : ev) prod += log(1.0 + (double)get_fw(u));
      if(prod > best_prod) {
        best_prod = prod;
        best_e = e;
      }
    }
  } else {
    for(int e = 0; e < (int)sat01.equs.size(); ++e) {
      const vector<int>& ev = sat01.equs[e].vars;
      double wsum = 0.0;
      for(int u : ev) {
        int id = sat01.vars[u].orig_id;
        if(id >= 0 && id < (int)act->size()) wsum += (*act)[id];
      }
      double wdeg = 1.0 + wsum / (double)ev.size();
      double ratio = (double)ev.size() / wdeg;
      if(ratio < best_ratio - 1e-12) {
        best_ratio = ratio;
        best_prod = -1.0;
        best_e = e;
      }
      if(fabs(ratio - best_ratio) <= 1e-12) {
        double prod = 0.0;
        for(int u : ev) prod += log(1.0 + (double)get_fw(u));
        if(prod > best_prod) {
          best_prod = prod;
          best_e = e;
        }
      }
    }
  }

  const vector<int>& ev = sat01.equs[best_e].vars;
  int best_v = ev[0];
  size_t best_deg = sat01.vars[best_v].equations.size();
  int best_w = get_fw(best_v);
  for(size_t i = 1; i < ev.size(); ++i) {
    int u = ev[i];
    size_t deg = sat01.vars[u].equations.size();
    int w = get_fw(u);
    if(deg > best_deg || (deg == best_deg && w > best_w)) {
      best_v = u;
      best_deg = deg;
      best_w = w;
    }
  }
  return best_v;
}

// 1-step strong branching / failed-literal probing on the top candidate
// minimal-size equations.  Returns:
//   Status::solved        if a probe directly solved the instance (in sat01)
//   Status::contradiction if failed-literal elimination refuted the node
//   Status::open          with chosen_var set (and precomputed_true holding
//                         the state after assign(chosen_var, True) when valid)
static Status probe_choose(Sat01& sat01, int& chosen_var,
                           Sat01& precomputed_true, bool& has_precomputed) {
  has_precomputed = false;
  for(;;) {
    int min_sz = INT_MAX;
    for(const Equation& equ : sat01.equs)
      if((int)equ.vars.size() < min_sz) min_sz = (int)equ.vars.size();

    // Rank minimal-size equations by balanced foe-weight product
    int n = (int)sat01.vars.size();
    vector<int> fw(n, -1);
    auto get_fw = [&](int v) -> int {
      if(fw[v] < 0) fw[v] = foe_weight(sat01, v);
      return fw[v];
    };
    vector<pair<double, int>> cands;
    for(int e = 0; e < (int)sat01.equs.size(); ++e) {
      const vector<int>& ev = sat01.equs[e].vars;
      if((int)ev.size() != min_sz) continue;
      double prod = 0.0;
      for(int u : ev) prod += log(1.0 + (double)get_fw(u));
      cands.emplace_back(-prod, e);
    }
    int max_eqs = min_sz <= 2 ? 3 : (min_sz <= 3 ? 2 : 1);
    if((int)cands.size() > max_eqs)
      partial_sort(cands.begin(), cands.begin() + max_eqs, cands.end());
    else
      sort(cands.begin(), cands.end());
    int n_eqs = min((int)cands.size(), max_eqs);

    bool found_failed = false;
    double best_eq_score = 1e300;
    int best_v = -1;
    Sat01 best_state;

    for(int ci = 0; ci < n_eqs && !found_failed; ++ci) {
      int e = cands[ci].second;
      const vector<int>& ev = sat01.equs[e].vars;
      double eq_score = 0.0;
      int eq_best_v = -1;
      int eq_best_rem = INT_MAX;
      Sat01 eq_best_state;

      for(int u : ev) {
        Sat01 trial = sat01;
        trial.quiet = true;
        trial.trace = nullptr;
        Status st = trial.assign(u, Value::True);
        if(st == Status::solved) {
          trial.quiet = sat01.quiet;
          trial.trace = sat01.trace;
          sat01 = std::move(trial);
          return Status::solved;
        }
        if(st == Status::contradiction) {
          // Failed literal: u must be False at this node!
          Status st2 = sat01.assign(u, Value::False);
          if(st2 != Status::open) return st2;
          found_failed = true;
          break;
        }
        int rem = (int)trial.vars.size();
        // Prefer smaller remaining subproblems (product of remaining sizes)
        eq_score += log(1.0 + (double)rem);
        if(rem < eq_best_rem) {
          eq_best_rem = rem;
          eq_best_v = u;
          trial.quiet = sat01.quiet;
          trial.trace = sat01.trace;
          eq_best_state = std::move(trial);
        }
      }
      if(!found_failed && eq_score < best_eq_score) {
        best_eq_score = eq_score;
        best_v = eq_best_v;
        best_state = std::move(eq_best_state);
      }
    }
    if(found_failed) continue;  // restart probing on the newly shrunken state
    chosen_var = best_v >= 0 ? best_v : 0;
    if(best_v >= 0) {
      precomputed_true = std::move(best_state);
      has_precomputed = true;
    }
    return Status::open;
  }
}

// Each guess makes the chosen variable true; a contradiction backtracks to
// the last guess still open and makes its variable false instead.  The state
// to backtrack to is kept in memory, as a copy of the instance at the guess.
bool solve(Sat01& sat01, int& depth, int& max_depth, int& n_guess,
           const char* dump_dir, BranchMode mode) {
  depth = max_depth = n_guess = 0;
  // Assign persistent original variable IDs for conflict activity tracking
  int n_orig = (int)sat01.vars.size();
  for(int v = 0; v < n_orig; ++v) sat01.vars[v].orig_id = v;
  vector<double> var_act(n_orig, 0.0);
  double act_bump = 1.0;

  auto bump_conflict = [&](const Sat01& st, int branch_id) {
    if(mode != BranchMode::Wdeg) return;
    for(int id : st.last_conflict)
      if(id >= 0 && id < n_orig) var_act[id] += act_bump;
    if(branch_id >= 0 && branch_id < n_orig) var_act[branch_id] += 0.25 * act_bump;
    act_bump *= 1.05;
    if(act_bump > 1e100) {
      for(double& a : var_act) a *= 1e-100;
      act_bump *= 1e-100;
    }
  };

  vector<pair<Sat01, int>> open;  // the instance at each open guess, and its variable
  for(;;) {
    int guess = 0;
    Sat01 precomputed;
    bool has_precomputed = false;
    Status status = Status::open;

    switch(mode) {
      case BranchMode::Balanced:
        guess = choose_equation_var(sat01, nullptr);
        break;
      case BranchMode::Degree:
        guess = choose_degree(sat01);
        break;
      case BranchMode::Mrv:
        guess = choose_mrv(sat01, false);
        break;
      case BranchMode::MrvFail:
        guess = choose_mrv(sat01, true);
        break;
      case BranchMode::Wdeg:
        guess = choose_equation_var(sat01, &var_act);
        break;
      case BranchMode::Probe:
        status = probe_choose(sat01, guess, precomputed, has_precomputed);
        break;
    }

    if(status == Status::open) {
      printf("Guess:\n%s\n", sat01.vars[guess].name.c_str());
      ++n_guess;
      if(dump_dir) {
        string name = string(dump_dir) + "/guess" + to_string(n_guess) + "_depth" +
          to_string(depth) + ".sat01";
        sat01.save_bin(name.c_str());
      }
      int guess_orig = sat01.vars[guess].orig_id;
      open.emplace_back(sat01, guess);
      if(++depth > max_depth) max_depth = depth;
      printf("Depth=%d\n", depth);
      if(has_precomputed) {
        sat01 = std::move(precomputed);
        if(!sat01.quiet)
          printf("%d variables, %d equations remain\n",
                 sat01.n_unassigned, (int)sat01.equs.size());
        status = Status::open;
      } else {
        status = sat01.assign(guess, Value::True);
      }
      if(status == Status::contradiction) {
        bump_conflict(sat01, guess_orig);
        puts("Backtracking ...");
      }
    } else if(status == Status::contradiction) {
      puts("Backtracking ...");
    }

    while(status == Status::contradiction && depth) {
      sat01 = std::move(open.back().first);
      int v = open.back().second;
      int v_orig = sat01.vars[v].orig_id;
      open.pop_back();
      --depth;
      printf("%d variables, %d equations\n", (int)sat01.vars.size(), (int)sat01.equs.size());
      printf("Depth=%d\n", depth);
      status = sat01.assign(v, Value::False);
      if(status == Status::contradiction) bump_conflict(sat01, v_orig);
    }
    if(status != Status::open) return status == Status::solved;
  }
}
