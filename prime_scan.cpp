/*****************************************************************************
!!  prime_scan: multi-threaded in-memory factoring -> SAT01 light & full    !!
!!  propagation scanner for primes across bit lengths.                      !!
*****************************************************************************/

// Builds factoring instances using the exact encoding of factor2sat01.cpp in
// memory (no disk I/O), runs light and full SAT01 propagation across worker
// threads, and optionally computes dim L_A = dim {u : A u in span(1)} modulo
// 10^9+7.  Build with `make prime_scan` (needs only C++20 + pthread; no BLAS).

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <algorithm>
#include <atomic>
#include <chrono>
#include <string>
#include <thread>
#include <vector>

#include "sat01.h"

using namespace std;

// Exact in-memory replica of factor2sat01.cpp -> Sat01::load_bin()
static Sat01 build_factor_sat01(uint64_t N) {
  vector<bool> prod;
  for(uint64_t t = N; t > 0; t >>= 1) prod.push_back((t & 1) != 0);
  int nbits = (int)prod.size();
  int m = nbits - 1;
  int h = (nbits + 1) / 2;
  int n_var = h + 5 * m + 13 * (h - 1) * (2 * m - h) / 2;
  int n_equ = 1 + 3 * m + 2 * (h - 1) * (4 * m - 2 * h + 1);

  Sat01 inst;
  inst.quiet = true;
  inst.n_unassigned = n_var;
  inst.vars.assign(n_var, Variable(n_var));
  inst.equs.reserve(n_equ);

  auto make_contra = [&](int a, int b) {
    inst.vars[a].foes.put(b);
    inst.vars[b].foes.put(a);
  };
  auto complete_causal = [&](int a, int b) {
    for(int k : inst.vars[b].foes.ones()) {
      inst.vars[a].foes.put(k);
      inst.vars[k].foes.put(a);
    }
  };
  auto add_equ = [&](initializer_list<int> vs) {
    int e = (int)inst.equs.size();
    inst.equs.emplace_back();
    Equation& eq = inst.equs.back();
    eq.vars.assign(vs.begin(), vs.end());
    eq.unassigned = (int)eq.vars.size();
    for(int v : eq.vars) inst.vars[v].equations.push_back(e);
  };

  int No = 0;
  vector<int> x(h), y(m);
  for(int ii = 0; ii < h; ++ii) x[ii] = No++;
  for(int jj = 0; jj < m; ++jj) y[jj] = No++;

  vector<vector<int>> xy[2][2];
  for(int a2 = 0; a2 <= 1; ++a2)
    for(int a1 = 0; a1 <= 1; ++a1) xy[a1][a2].resize(h);

  for(int ii = 0; ii < h; ++ii) {
    int len = min(nbits - ii, m);
    for(int a2 = 0; a2 <= 1; ++a2)
      for(int a1 = 0; a1 <= 1; ++a1) xy[a1][a2][ii].resize(len);
    for(int jj = 0; jj < m; ++jj) {
      if(jj < len) {
        for(int a2 = 0; a2 <= 1; ++a2)
          for(int a1 = 0; a1 <= 1; ++a1) xy[a1][a2][ii][jj] = No++;

        make_contra(x[ii], xy[0][0][ii][jj]);
        make_contra(y[jj], xy[0][0][ii][jj]);
        make_contra(y[jj], xy[1][0][ii][jj]);
        make_contra(x[ii], xy[0][1][ii][jj]);

        for(int ii1 = 0; ii1 < ii; ++ii1)
          for(int a1 = 0; a1 <= 1; ++a1)
            for(int a2 = 0; a2 <= 1; ++a2)
              for(int a3 = 0; a3 <= 1; ++a3)
                make_contra(xy[a1][a3][ii][jj], xy[a2][1 - a3][ii1][jj]);
        for(int jj1 = 0; jj1 < jj; ++jj1)
          for(int a1 = 0; a1 <= 1; ++a1)
            for(int a2 = 0; a2 <= 1; ++a2)
              for(int a3 = 0; a3 <= 1; ++a3)
                make_contra(xy[a1][a2][ii][jj], xy[1 - a1][a3][ii][jj1]);

        make_contra(xy[1][0][ii][jj], xy[0][0][ii][jj]);
        make_contra(xy[0][1][ii][jj], xy[0][0][ii][jj]);
        make_contra(xy[1][1][ii][jj], xy[0][0][ii][jj]);
        make_contra(xy[0][1][ii][jj], xy[1][0][ii][jj]);
        make_contra(xy[1][1][ii][jj], xy[1][0][ii][jj]);
        make_contra(xy[1][1][ii][jj], xy[0][1][ii][jj]);

        add_equ({x[ii], xy[0][0][ii][jj], xy[0][1][ii][jj]});
        add_equ({y[jj], xy[0][0][ii][jj], xy[1][0][ii][jj]});
        add_equ({xy[0][0][ii][jj], xy[1][0][ii][jj], xy[0][1][ii][jj], xy[1][1][ii][jj]});
      } else {
        make_contra(x[ii], y[jj]);
      }
    }
  }
  for(int ii = 2; ii < h; ++ii) {
    for(int jj = m - ii + 1; jj < m; ++jj) {
      int jj0 = nbits - ii;
      for(int a1 = 0; a1 <= 1; ++a1)
        for(int ii1 = 0; ii1 < nbits - jj; ++ii1) {
          make_contra(x[ii], xy[a1][1][ii1][jj]);
          for(int a2 = 0; a2 <= 1; ++a2)
            for(int jj1 = 0; jj1 < jj0; ++jj1)
              make_contra(xy[1][a2][ii][jj1], xy[a1][1][ii1][jj]);
        }
      for(int a2 = 0; a2 <= 1; ++a2)
        for(int jj1 = 0; jj1 < jj0; ++jj1)
          make_contra(y[jj], xy[1][a2][ii][jj1]);
    }
  }
  inst.vars[xy[1][1][0][0]].value = prod[0] ? Value::True : Value::False;

  vector<vector<int>> s(h - 1), q(h - 1);
  for(int ii = 0; ii < h - 1; ++ii) {
    s[ii].resize(m - ii - 1);
    for(int jj = 0; jj < m - ii - 1; ++jj) s[ii][jj] = No++;
    inst.vars[s[ii][0]].value = prod[1 + ii] ? Value::True : Value::False;
    q[ii].resize(m - ii - 1);
    for(int jj = 0; jj < m - ii - 1; ++jj) q[ii][jj] = No++;
  }
  for(int jj = 1; jj <= m - h; ++jj)
    inst.vars[s[h - 2][jj]].value = prod[h - 1 + jj] ? Value::True : Value::False;

  vector<int> l0[2][2];
  for(int a1 = 0; a1 <= 1; ++a1)
    for(int a2 = 0; a2 <= 1; ++a2)
      if(!(a1 && a2)) l0[a1][a2].resize(h - 1);

  vector<vector<int>> l[2][2][2];
  for(int a1 = 0; a1 <= 1; ++a1)
    for(int a2 = 0; a2 <= 1; ++a2)
      for(int a3 = 0; a3 <= 1; ++a3)
        if(!(a1 && a2 && a3)) {
          l[a1][a2][a3].resize(h - 1);
          for(int ii = 0; ii < h - 1; ++ii) l[a1][a2][a3][ii].resize(m - ii - 2);
        }

  for(int ii = 0; ii < h - 1; ++ii) {
    int s0 = ii ? s[ii - 1][1] : xy[1][1][0][1];
    for(int a2 = 0; a2 <= 1; ++a2)
      for(int a1 = 0; a1 <= 1; ++a1)
        if(!(a1 && a2)) l0[a1][a2][ii] = No++;

    complete_causal(l0[1][0][ii], s0);
    complete_causal(l0[0][1][ii], xy[1][1][ii + 1][0]);
    complete_causal(q[ii][0], s0);
    complete_causal(q[ii][0], xy[1][1][ii + 1][0]);
    make_contra(s0, l0[0][0][ii]);
    make_contra(xy[1][1][ii + 1][0], l0[0][0][ii]);
    make_contra(xy[1][1][ii + 1][0], l0[1][0][ii]);
    make_contra(s0, l0[0][1][ii]);
    make_contra(l0[0][0][ii], l0[1][0][ii]);
    make_contra(l0[0][0][ii], l0[0][1][ii]);
    make_contra(l0[1][0][ii], l0[0][1][ii]);
    make_contra(s[ii][0], l0[0][0][ii]);
    make_contra(q[ii][0], l0[0][0][ii]);
    make_contra(q[ii][0], l0[1][0][ii]);
    make_contra(q[ii][0], l0[0][1][ii]);
    make_contra(s[ii][0], q[ii][0]);

    add_equ({s[ii][0], q[ii][0], l0[0][0][ii]});
    add_equ({q[ii][0], l0[0][0][ii], l0[1][0][ii], l0[0][1][ii]});
    add_equ({s0, l0[0][0][ii], l0[0][1][ii]});
    add_equ({xy[1][1][ii + 1][0], l0[0][0][ii], l0[1][0][ii]});

    for(int jj = 1; jj < m - ii - 1; ++jj) {
      int s1 = ii ? s[ii - 1][jj + 1] : xy[1][1][0][jj + 1];
      for(int a3 = 0; a3 <= 1; ++a3)
        for(int a2 = 0; a2 <= 1; ++a2)
          for(int a1 = 0; a1 <= 1; ++a1)
            if(!(a1 && a2 && a3)) l[a1][a2][a3][ii][jj - 1] = No++;

      for(int a3 = 0; a3 <= 1; ++a3)
        for(int a2 = 0; a2 <= 1; ++a2)
          for(int a1 = 0; a1 <= 1; ++a1)
            if(!(a1 && a2 && a3)) {
              if(a1) complete_causal(l[a1][a2][a3][ii][jj - 1], s1);
              if(a2) complete_causal(l[a1][a2][a3][ii][jj - 1], xy[1][1][ii + 1][jj]);
              if(a3) complete_causal(l[a1][a2][a3][ii][jj - 1], q[ii][jj - 1]);
            }
      for(int a3 = 0; a3 <= 1; ++a3)
        for(int a2 = 0; a2 <= 1; ++a2)
          for(int a1 = 0; a1 <= 1; ++a1)
            if(!(a1 && a2 && a3)) {
              if(!a1) make_contra(l[a1][a2][a3][ii][jj - 1], s1);
              if(!a2) make_contra(l[a1][a2][a3][ii][jj - 1], xy[1][1][ii + 1][jj]);
              if(!a3) make_contra(l[a1][a2][a3][ii][jj - 1], q[ii][jj - 1]);
              if(a1 + a2 + a3 == 1) make_contra(q[ii][jj], l[a1][a2][a3][ii][jj - 1]);
              else {
                make_contra(s[ii][jj], l[a1][a2][a3][ii][jj - 1]);
                if(!(a1 || a2 || a3)) make_contra(l[a1][a2][a3][ii][jj - 1], q[ii][jj]);
              }
            }
      for(int b1 = 1; b1 < 7; ++b1)
        for(int b2 = 0; b2 < b1; ++b2)
          make_contra(l[b1 & 1][(b1 & 2) >> 1][(b1 & 4) >> 2][ii][jj - 1],
                      l[b2 & 1][(b2 & 2) >> 1][(b2 & 4) >> 2][ii][jj - 1]);

      add_equ({s1, l[0][0][0][ii][jj - 1], l[0][1][0][ii][jj - 1],
               l[0][0][1][ii][jj - 1], l[0][1][1][ii][jj - 1]});
      add_equ({xy[1][1][ii + 1][jj], l[0][0][0][ii][jj - 1], l[1][0][0][ii][jj - 1],
               l[0][0][1][ii][jj - 1], l[1][0][1][ii][jj - 1]});
      add_equ({q[ii][jj - 1], l[0][0][0][ii][jj - 1], l[1][0][0][ii][jj - 1],
               l[0][1][0][ii][jj - 1], l[1][1][0][ii][jj - 1]});
      add_equ({s[ii][jj], l[0][0][0][ii][jj - 1], l[1][1][0][ii][jj - 1],
               l[1][0][1][ii][jj - 1], l[0][1][1][ii][jj - 1]});
      add_equ({q[ii][jj], l[0][0][0][ii][jj - 1], l[1][0][0][ii][jj - 1],
               l[0][1][0][ii][jj - 1], l[0][0][1][ii][jj - 1]});
    }
  }

  {
    int e = (int)inst.equs.size();
    inst.equs.emplace_back();
    Equation& eq = inst.equs.back();
    eq.vars.reserve(2 * (h - 1));
    for(int ii = 1; ii < h; ++ii) {
      eq.vars.push_back(xy[1][1][ii][m - ii]);
      for(int jj = 0; jj < h - 1; ++jj) make_contra(xy[1][1][ii][m - ii], q[jj][m - jj - 2]);
    }
    for(int ii = 0; ii < h - 1; ++ii) {
      eq.vars.push_back(q[ii][m - ii - 2]);
      for(int jj = 0; jj < ii; ++jj) make_contra(q[ii][m - ii - 2], q[jj][m - jj - 2]);
    }
    eq.unassigned = (int)eq.vars.size();
    for(int v : eq.vars) inst.vars[v].equations.push_back(e);
  }
  return inst;
}

// Deterministic Miller-Rabin for 64-bit integers
static uint64_t mulmod(uint64_t a, uint64_t b, uint64_t mod) {
  return (uint64_t)((__uint128_t)a * b % mod);
}
static uint64_t powmod(uint64_t a, uint64_t d, uint64_t mod) {
  uint64_t r = 1;
  while(d) {
    if(d & 1) r = mulmod(r, a, mod);
    a = mulmod(a, a, mod);
    d >>= 1;
  }
  return r;
}
static bool is_prime(uint64_t n) {
  if(n < 2) return false;
  static const uint64_t small[] = {2,3,5,7,11,13,17,19,23,29,31,37};
  for(uint64_t p : small) {
    if(n == p) return true;
    if(n % p == 0) return false;
  }
  uint64_t d = n - 1;
  int s = 0;
  while((d & 1) == 0) { d >>= 1; ++s; }
  for(uint64_t a : small) {
    uint64_t x = powmod(a, d, n);
    if(x == 1 || x == n - 1) continue;
    bool comp = true;
    for(int r = 1; r < s; ++r) {
      x = mulmod(x, x, n);
      if(x == n - 1) { comp = false; break; }
    }
    if(comp) return false;
  }
  return true;
}

// Exact dim L_A = dim {u : A u in span(1)} computed modulo 10^9+7
static int compute_dim_LA(const Sat01& inst) {
  int n = (int)inst.vars.size();
  int m = (int)inst.equs.size();
  if(n == 0 || m == 0) return 0;
  const uint64_t MOD = 1000000007ULL;
  auto invmod = [&](uint64_t a) -> uint64_t {
    uint64_t r = 1, e = MOD - 2;
    while(e) { if(e & 1) r = (r * a) % MOD; a = (a * a) % MOD; e >>= 1; }
    return r;
  };
  int cols = n + 1;
  vector<vector<uint32_t>> M(m, vector<uint32_t>(cols, 0));
  for(int e = 0; e < m; ++e) {
    for(int v : inst.equs[e].vars) M[e][v] = 1;
    M[e][n] = 1;
  }
  int rankA = 0, r = 0;
  for(int c = 0; c < n && r < m; ++c) {
    int piv = -1;
    for(int i = r; i < m; ++i) if(M[i][c]) { piv = i; break; }
    if(piv < 0) continue;
    if(piv != r) swap(M[piv], M[r]);
    uint64_t inv = invmod(M[r][c]);
    for(int j = c; j < cols; ++j) M[r][j] = (uint32_t)((M[r][j] * inv) % MOD);
    for(int i = r + 1; i < m; ++i) {
      uint64_t f = M[i][c];
      if(!f) continue;
      for(int j = c; j < cols; ++j)
        M[i][j] = (uint32_t)((MOD + M[i][j] - (f * M[r][j]) % MOD) % MOD);
    }
    ++r;
    ++rankA;
  }
  bool rhs_in = true;
  for(int i = r; i < m; ++i) if(M[i][n] != 0) { rhs_in = false; break; }
  return (n - rankA) + (rhs_in ? 1 : 0);
}

struct Row {
  uint64_t p = 0;
  int bits = 0;
  int raw_n = 0, raw_m = 0;
  int light_n = 0, light_m = 0;
  bool open = false;
  int full_n = 0, full_m = 0, full_d = 0;
  int64_t full_contra = 0;
  double prop_ms = 0.0;
};

static Row eval_prime(uint64_t p, bool do_light, bool do_dim) {
  Row res;
  res.p = p;
  res.bits = 64 - __builtin_clzll(p);
  Sat01 base = build_factor_sat01(p);
  res.raw_n = (int)base.vars.size();
  res.raw_m = (int)base.equs.size();
  if(do_light) {
    Sat01 lt = base;
    if(lt.light_preprocess() == Status::open) {
      res.light_n = (int)lt.vars.size();
      res.light_m = (int)lt.equs.size();
    }
  }
  auto t0 = chrono::steady_clock::now();
  Status st = base.preprocess();
  res.prop_ms = chrono::duration<double, milli>(chrono::steady_clock::now() - t0).count();
  if(st == Status::open) {
    res.open = true;
    res.full_n = (int)base.vars.size();
    res.full_m = (int)base.equs.size();
    int64_t c2 = 0;
    for(const Variable& v : base.vars) {
      const bool_vector::word* w = v.foes.words();
      int nw = v.foes.n_words();
      for(int k = 0; k < nw; ++k) c2 += __builtin_popcountll(w[k]);
    }
    res.full_contra = c2 / 2;
    if(do_dim) res.full_d = compute_dim_LA(base);
  }
  return res;
}

int main(int argc, char** argv) {
  if(argc < 2) {
    fprintf(stderr,
            "Usage:\n"
            "  %s range <lo> <hi> [--dim] [--light] [--all] [--threads T] [-o OUT]\n"
            "  %s sample <bits> <count> [--dim] [--light] [--all] [--threads T] [-o OUT]\n"
            "  %s list [--dim] [--light] [--threads T] [-o OUT] <p1> <p2> ...\n",
            argv[0], argv[0], argv[0]);
    return 1;
  }
  bool do_dim = false, do_light = false, print_all = false;
  int nthreads = max(1u, thread::hardware_concurrency());
  const char* out_path = nullptr;
  vector<uint64_t> primes;

  string mode = argv[1];
  int idx = 2;
  if(mode == "range" && argc >= 4) {
    uint64_t lo = strtoull(argv[2], nullptr, 10);
    uint64_t hi = strtoull(argv[3], nullptr, 10);
    idx = 4;
    for(; idx < argc; ++idx) {
      if(!strcmp(argv[idx], "--dim")) do_dim = true;
      else if(!strcmp(argv[idx], "--light")) do_light = true;
      else if(!strcmp(argv[idx], "--all")) print_all = true;
      else if(!strcmp(argv[idx], "-o") && idx + 1 < argc) out_path = argv[++idx];
      else if(!strcmp(argv[idx], "--threads") && idx + 1 < argc) nthreads = atoi(argv[++idx]);
    }
    for(uint64_t x = max<uint64_t>(lo, 5); x <= hi; ++x)
      if(is_prime(x)) primes.push_back(x);
  } else if(mode == "sample" && argc >= 4) {
    int b = atoi(argv[2]);
    int cnt = atoi(argv[3]);
    idx = 4;
    for(; idx < argc; ++idx) {
      if(!strcmp(argv[idx], "--dim")) do_dim = true;
      else if(!strcmp(argv[idx], "--light")) do_light = true;
      else if(!strcmp(argv[idx], "--all")) print_all = true;
      else if(!strcmp(argv[idx], "-o") && idx + 1 < argc) out_path = argv[++idx];
      else if(!strcmp(argv[idx], "--threads") && idx + 1 < argc) nthreads = atoi(argv[++idx]);
    }
    uint64_t lo = (1ULL << (b - 1)) + 1;
    uint64_t hi = (1ULL << b) - 1;
    for(int k = 0; k < cnt; ++k) {
      uint64_t target = (cnt == 1)
                            ? hi
                            : (lo + (uint64_t)((double)k / (double)(cnt - 1) * (double)(hi - lo))) | 1ULL;
      uint64_t cand = target;
      if(k == cnt - 1) {
        while(cand >= lo && !is_prime(cand)) cand -= 2;
      } else {
        while(cand <= hi && !is_prime(cand)) cand += 2;
      }
      if(cand >= lo && cand <= hi && is_prime(cand)) primes.push_back(cand);
    }
    sort(primes.begin(), primes.end());
    primes.erase(unique(primes.begin(), primes.end()), primes.end());
  } else if(mode == "list") {
    for(; idx < argc; ++idx) {
      if(!strcmp(argv[idx], "--dim")) do_dim = true;
      else if(!strcmp(argv[idx], "--light")) do_light = true;
      else if(!strcmp(argv[idx], "--all")) print_all = true;
      else if(!strcmp(argv[idx], "-o") && idx + 1 < argc) out_path = argv[++idx];
      else if(!strcmp(argv[idx], "--threads") && idx + 1 < argc) nthreads = atoi(argv[++idx]);
      else primes.push_back(strtoull(argv[idx], nullptr, 10));
    }
    print_all = true;
  } else {
    fprintf(stderr, "Invalid mode or arguments.\n");
    return 1;
  }

  vector<Row> results(primes.size());
  atomic<size_t> next_i{0};
  int T = max(1, min(nthreads, (int)primes.size()));
  vector<thread> workers;
  for(int t = 0; t < T; ++t) {
    workers.emplace_back([&]() {
      for(;;) {
        size_t i = next_i.fetch_add(1);
        if(i >= primes.size()) break;
        results[i] = eval_prime(primes[i], do_light, do_dim);
      }
    });
  }
  for(thread& th : workers) th.join();

  FILE* fout = out_path ? fopen(out_path, "w") : stdout;
  fprintf(fout, "# p bits raw_n raw_m light_n light_m open full_n full_m full_d full_contra prop_ms\n");
  int n_open = 0;
  for(const Row& r : results) {
    if(r.open) ++n_open;
    if(print_all || r.open) {
      fprintf(fout, "%llu %d %d %d %d %d %d %d %d %d %lld %.2f\n",
              (unsigned long long)r.p, r.bits, r.raw_n, r.raw_m,
              r.light_n, r.light_m, r.open ? 1 : 0,
              r.full_n, r.full_m, r.full_d, (long long)r.full_contra, r.prop_ms);
    }
  }
  if(out_path) fclose(fout);
  fprintf(stderr, "TOTAL=%zu OPEN=%d (%.2f%%)\n",
          results.size(), n_open,
          results.empty() ? 0.0 : 100.0 * (double)n_open / (double)results.size());
  return 0;
}
