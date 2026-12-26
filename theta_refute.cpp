/*****************************************************************************
!!  theta_refute: matrix-free O(n^2 d) Lovasz theta / Schrijver theta'      !!
!!  dual refuter for propagated SAT01 instances.                            !!
*****************************************************************************/

// Theory:
//   On a SAT01(A, Gamma) instance with m equations and weights w_i = |eq(i)|,
//   the equation wrapper H_A = z z^T + m (I - D^{-1/2} A^T A D^{-1/2}) has
//   lambda_max(H_A) = m on L_A = D^{1/2} {u : A u in span(1)} of dimension d.
//   Let B (n x d) be an orthonormal basis of L_A, and let K be the dual cone:
//     Lovasz theta:     K = {R = R^T : R_ii = 0, R_ij = 0 on E(G)}
//     Schrijver theta': K = {R = R^T : R_ii = 0, R_ij <= 0 on E(G)}
//   (entries on contradictions Gamma are free).  Then:
//     theta(Gamma, w) < m  (resp. theta' < m)
//     <=> {B Y B^T : Y >= 0, tr Y = 1} cap K^polar = empty
//     <=> exists R in K with B^T R B > 0
//     <=> exists R in K, t > 0 with lambda_max(H_A - t R) < m.
//
//   Over-relaxed ADMM on {B Y B^T : Y in S_d} cap K^polar costs O(n^2 d) per
//   iteration (dsymm + dgemm + dsyevd + dsyrk, lower triangle only, O(n^2) RAM).
//   Whenever the dual variable U in K satisfies B^T U B > 0, Cholesky
//   factorization (dpotrf) of u*I - (H_A - t U/||U||_F) certifies
//   lambda_max(H_A - t U/||U||_F) < u < m rigorously.

#include "theta_refute.h"

#include <math.h>
#include <float.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <algorithm>
#include <chrono>
#include <vector>
#include <cblas.h>

using namespace std;

extern "C" {
void dsyevd_(const char* jobz, const char* uplo, const int* n,
             double* a, const int* lda, double* w,
             double* work, const int* lwork, int* iwork, const int* liwork,
             int* info, size_t jobz_len, size_t uplo_len);

void dsyevr_(const char* jobz, const char* range, const char* uplo,
             const int* n, double* a, const int* lda,
             const double* vl, const double* vu, const int* il, const int* iu,
             const double* abstol, int* m, double* w, double* z, const int* ldz,
             int* isuppz, double* work, const int* lwork,
             int* iwork, const int* liwork, int* info,
             size_t jobz_len, size_t range_len, size_t uplo_len);

void dpotrf_(const char* uplo, const int* n, double* a, const int* lda,
             int* info, size_t uplo_len);
}

static double sec_since(chrono::steady_clock::time_point t0) {
  return chrono::duration<double>(chrono::steady_clock::now() - t0).count();
}

// Reusable workspace for dsyevd_ (falls back to dsyevr_ on failure)
struct EigWorkspace {
  int n = 0;
  vector<double> work;
  vector<int> iwork;
  vector<double> copy;
  vector<int> isuppz;

  void prepare(int dim) {
    if(dim <= n) return;
    n = dim;
    char jobz = 'V', uplo = 'L';
    double wq = 0.0;
    int iwq = 0, lwork = -1, liwork = -1, info = 0;
    dsyevd_(&jobz, &uplo, &n, nullptr, &n, nullptr,
            &wq, &lwork, &iwq, &liwork, &info, 1, 1);
    lwork = max((int)wq + 16, 1 + 6 * n + 2 * n * n);
    liwork = max(iwq + 16, 3 + 5 * n);
    work.resize(lwork);
    iwork.resize(liwork);
  }

  // Computes all eigenvalues (ascending) and optionally eigenvectors (jobz='V')
  // of lower triangle of a (overwritten in place with eigenvectors if jobz='V').
  int solve(int dim, double* a, double* w, bool need_vecs) {
    prepare(dim);
    char jobz = need_vecs ? 'V' : 'N', uplo = 'L';
    int lwork = (int)work.size(), liwork = (int)iwork.size(), info = 0;
    // Save a copy only if we need fallback
    copy.assign(a, a + (size_t)dim * dim);
    dsyevd_(&jobz, &uplo, &dim, a, &dim, w,
            work.data(), &lwork, iwork.data(), &liwork, &info, 1, 1);
    if(info == 0) return 0;

    // Fallback to dsyevr_
    char range = 'A';
    double vl = 0.0, vu = 0.0, abstol = 0.0;
    int il = 0, iu = 0, m_found = 0;
    isuppz.resize(2 * (size_t)dim);
    double wq = 0.0;
    int iwq = 0, lw = -1, liw = -1;
    double zdummy = 0.0;
    double* zptr = need_vecs ? a : &zdummy;
    dsyevr_(&jobz, &range, &uplo, &dim, copy.data(), &dim, &vl, &vu, &il, &iu,
            &abstol, &m_found, w, zptr, &dim, isuppz.data(),
            &wq, &lw, &iwq, &liw, &info, 1, 1, 1);
    lw = max((int)wq + 16, 26 * dim);
    liw = max(iwq + 16, 10 * dim);
    if((int)work.size() < lw) work.resize(lw);
    if((int)iwork.size() < liw) iwork.resize(liw);
    dsyevr_(&jobz, &range, &uplo, &dim, copy.data(), &dim, &vl, &vu, &il, &iu,
            &abstol, &m_found, w, zptr, &dim, isuppz.data(),
            work.data(), &lw, iwork.data(), &liw, &info, 1, 1, 1);
    return info;
  }
};

// Check whether u*I - (HA - t * R) is strictly positive definite via Cholesky
// on its lower triangle.  HA and R are n x n column-major (lower triangle used).
static bool chol_certifies(int n, const double* HA, const double* R,
                           double t, double u_bound, vector<double>& buf) {
  buf.resize((size_t)n * n);
  for(int j = 0; j < n; ++j) {
    size_t col = (size_t)j * n;
    for(int i = j; i < n; ++i)
      buf[col + i] = -HA[col + i] + t * R[col + i];
    buf[col + j] += u_bound;
  }
  char uplo = 'L';
  int info = 0;
  dpotrf_(&uplo, &n, buf.data(), &n, &info, 1);
  return info == 0;
}

// Given dual cone vector U (lower triangle) with B^T U B >= lmin_norm * ||U||_F * I,
// search t > 0 and certify the tightest upper bound u < m via Cholesky.
static bool certify_dual(int n, double m, double gap_HA,
                         const double* HA, const double* U,
                         double unorm, double lmin_norm,
                         double cert_tol, double& best_u, double& best_t,
                         vector<double>& Rhat, vector<double>& chol_buf) {
  if(!(unorm > 0.0) || !(lmin_norm > 0.0)) return false;
  Rhat.assign((size_t)n * n, 0.0);
  double inv = 1.0 / unorm;
  for(int j = 0; j < n; ++j) {
    size_t col = (size_t)j * n;
    for(int i = j; i < n; ++i) Rhat[col + i] = U[col + i] * inv;
  }
  // Schur-complement scale estimate for optimal step t
  double t0 = 0.5 * lmin_norm * gap_HA;
  if(!(t0 > 1e-12)) t0 = 1e-8;
  static const double MULTS[] = {0.01, 0.05, 0.2, 0.5, 1.0, 2.0, 5.0, 15.0, 50.0, 200.0};
  double u_req = m * (1.0 - cert_tol);
  best_u = m;
  best_t = 0.0;
  bool any_ok = false;

  for(double mult : MULTS) {
    double t = t0 * mult;
    if(!chol_certifies(n, HA, Rhat.data(), t, u_req, chol_buf)) continue;
    any_ok = true;
    // Bisect upper bound u in [m - max_drop, u_req] for this t
    double hi = u_req;
    double step_drop = max(cert_tol * m, 0.5 * t * lmin_norm);
    double lo = m - step_drop;
    while(lo > 0.0 && chol_certifies(n, HA, Rhat.data(), t, lo, chol_buf)) {
      hi = lo;
      step_drop *= 4.0;
      lo = max(0.0, m - step_drop);
    }
    for(int b = 0; b < 14; ++b) {
      double mid = 0.5 * (lo + hi);
      if(chol_certifies(n, HA, Rhat.data(), t, mid, chol_buf)) hi = mid;
      else lo = mid;
    }
    if(hi < best_u) {
      best_u = hi;
      best_t = t;
    }
  }
  return any_ok && best_u < u_req;
}

// Simplex projection of ascending eigenvalues w[0..d-1] onto {p >= 0, sum p = 1}.
// Returns number of strictly positive entries r (stored in p[d-r..d-1]).
static int project_simplex_asc(int d, const double* w, double* p) {
  double sum = 0.0;
  int r = 0;
  double tau = 0.0;
  for(int k = 1; k <= d; ++k) {
    double v = w[d - k];
    sum += v;
    double cand = (sum - 1.0) / (double)k;
    if(v > cand) {
      r = k;
      tau = cand;
    } else {
      break;
    }
  }
  for(int i = 0; i < d - r; ++i) p[i] = 0.0;
  for(int i = d - r; i < d; ++i) p[i] = w[i] - tau;
  return r;
}

RefuteResult theta_refute(const Sat01& sat01, const RefuteOptions& opts) {
  RefuteResult res;
  int n = (int)sat01.vars.size();
  int m = (int)sat01.equs.size();
  res.n = n;
  res.m = m;
  res.cert_lmax = (double)m;
  if(n == 0 || m == 0) return res;

  chrono::steady_clock::time_point t_setup = chrono::steady_clock::now();

  // Weights w_i = number of equations containing variable i, z_i = sqrt(w_i)
  vector<double> w(n), z(n), invz(n);
  for(int i = 0; i < n; ++i) {
    w[i] = (double)sat01.vars[i].equations.size();
    z[i] = sqrt(w[i]);
    invz[i] = 1.0 / z[i];
  }

  // Build H_A = z z^T + m (I - D^{-1/2} A^T A D^{-1/2}) in lower triangle
  size_t nn = (size_t)n * n;
  vector<double> HA(nn, 0.0);
  for(int j = 0; j < n; ++j) {
    size_t col = (size_t)j * n;
    for(int i = j; i < n; ++i) HA[col + i] = z[i] * z[j];
  }
  double md = (double)m;
  for(const Equation& equ : sat01.equs) {
    const vector<int>& vs = equ.vars;
    size_t sz = vs.size();
    for(size_t a = 0; a < sz; ++a) {
      int u = vs[a];
      for(size_t b = a + 1; b < sz; ++b) {
        int v = vs[b];
        // vs is ascending, so v > u => lower triangle index is col u, row v
        HA[(size_t)u * n + v] -= md * invz[u] * invz[v];
      }
    }
  }

  // Eigendecompose H_A to extract orthonormal basis B of L_A = ker(m I - H_A)
  vector<double> HA_eig = HA;
  vector<double> lam_HA(n);
  EigWorkspace eig_n;
  eig_n.solve(n, HA_eig.data(), lam_HA.data(), true);

  double tol_top = 100.0 * (double)n * DBL_EPSILON * md;
  int first_top = n;
  while(first_top > 0 && lam_HA[first_top - 1] >= md - tol_top) --first_top;
  int d = n - first_top;
  res.d = d;
  res.gap_HA = first_top > 0 ? md - lam_HA[first_top - 1] : md;

  if(d == 0) {
    // H_A itself already has lambda_max < m!
    res.setup_sec = sec_since(t_setup);
    res.status = RefuteStatus::Refuted;
    res.cert_lmax = lam_HA[n - 1];
    return res;
  }

  // B is n x d column-major: last d columns of HA_eig
  vector<double> B((size_t)n * d);
  memcpy(B.data(), HA_eig.data() + (size_t)first_top * n, sizeof(double) * (size_t)n * d);

  // Entry mask (lower triangle only needed): 0=diag, 1=contradiction, 2=edge
  vector<uint8_t> mask(nn, 0);
  for(int j = 0; j < n; ++j) {
    size_t col = (size_t)j * n;
    const bool_vector& foes = sat01.vars[j].foes;
    for(int i = j + 1; i < n; ++i)
      mask[col + i] = foes.at(i) ? 1 : 2;
  }

  res.setup_sec = sec_since(t_setup);
  chrono::steady_clock::time_point t_admm = chrono::steady_clock::now();

  // ADMM buffers (all symmetric n x n matrices store lower triangle only)
  vector<double> S(nn, 0.0), X(nn, 0.0), U(nn, 0.0), M(nn, 0.0);
  vector<double> tmp_nd((size_t)n * d, 0.0);
  vector<double> BV((size_t)n * d, 0.0);
  vector<double> G((size_t)d * d, 0.0);
  vector<double> BTUB((size_t)d * d, 0.0);
  vector<double> evals(d, 0.0), probs(d, 0.0), u_evals(d, 0.0);
  vector<double> Rhat, chol_buf;
  EigWorkspace eig_d;

  // Initialize Y = I_d / d => S = (1/d) B B^T, X = Pi_B(S), U = 0, M = X
  cblas_dsyrk(CblasColMajor, CblasLower, CblasNoTrans, n, d,
              1.0 / (double)d, B.data(), n, 0.0, S.data(), n);
  const bool sch = opts.schrijver;
  for(int j = 0; j < n; ++j) {
    size_t col = (size_t)j * n;
    X[col + j] = M[col + j] = S[col + j];
    for(int i = j + 1; i < n; ++i) {
      size_t idx = col + i;
      double s_ij = S[idx];
      uint8_t mk = mask[idx];
      double u_ij = (mk == 1) ? s_ij : ((mk == 2 && sch && s_ij < 0.0) ? s_ij : 0.0);
      X[idx] = M[idx] = s_ij - u_ij;
    }
  }

  const double alpha = opts.alpha;
  const double one_m_alpha = 1.0 - alpha;
  int polish_left = -1;
  int last_r = d;

  for(int it = 1; it <= opts.max_iter; ++it) {
    // 1. G = B^T M B (d x d, lower triangle symmetrized)
    cblas_dsymm(CblasColMajor, CblasLeft, CblasLower, n, d,
                1.0, M.data(), n, B.data(), n, 0.0, tmp_nd.data(), n);
    cblas_dgemm(CblasColMajor, CblasTrans, CblasNoTrans, d, d, n,
                1.0, B.data(), n, tmp_nd.data(), n, 0.0, G.data(), d);
    for(int j = 0; j < d; ++j)
      for(int i = j + 1; i < d; ++i)
        G[(size_t)j * d + i] = 0.5 * (G[(size_t)j * d + i] + G[(size_t)i * d + j]);

    // 2. Project G onto spectrahedron S_d = {Y >= 0, tr(Y) = 1}
    eig_d.solve(d, G.data(), evals.data(), true);
    int r = project_simplex_asc(d, evals.data(), probs.data());
    last_r = r;

    // 3. Form S = B Y B^T = (B V_s)(B V_s)^T (lower triangle via dsyrk)
    // Scale the top r columns of G (which holds eigenvectors) by sqrt(probs)
    double* Vtop = G.data() + (size_t)(d - r) * d;
    for(int k = 0; k < r; ++k) {
      double sp = sqrt(probs[d - r + k]);
      cblas_dscal(d, sp, Vtop + (size_t)k * d, 1);
    }
    cblas_dgemm(CblasColMajor, CblasNoTrans, CblasNoTrans, n, r, d,
                1.0, B.data(), n, Vtop, d, 0.0, BV.data(), n);
    cblas_dsyrk(CblasColMajor, CblasLower, CblasNoTrans, n, r,
                1.0, BV.data(), n, 0.0, S.data(), n);

    // 4. Over-relaxed ADMM projection onto K^polar / K in a single lower-triangle sweep
    bool do_check = (it % opts.check_every == 0) || (polish_left == 0) || (it == opts.max_iter);
    double pres2 = 0.0, unorm2 = 0.0;
    for(int j = 0; j < n; ++j) {
      size_t col = (size_t)j * n;
      // Diagonal: mask == 0 => u_new = 0
      double w_jj = alpha * S[col + j] + one_m_alpha * X[col + j] + U[col + j];
      X[col + j] = w_jj;
      U[col + j] = 0.0;
      M[col + j] = w_jj;
      for(int i = j + 1; i < n; ++i) {
        size_t idx = col + i;
        double s_ij = S[idx];
        double w_ij = alpha * s_ij + one_m_alpha * X[idx] + U[idx];
        uint8_t mk = mask[idx];
        double u_new = 0.0;
        if(mk == 1) u_new = w_ij;
        else if(mk == 2 && sch && w_ij < 0.0) u_new = w_ij;
        double x_new = w_ij - u_new;
        X[idx] = x_new;
        U[idx] = u_new;
        M[idx] = x_new - u_new;
        if(do_check) {
          unorm2 += 2.0 * u_new * u_new;
          double p_ij = (mk == 1) ? s_ij : ((mk == 2 && sch && s_ij < 0.0) ? s_ij : 0.0);
          pres2 += 2.0 * p_ij * p_ij;
        }
      }
    }

    if(polish_left > 0) --polish_left;

    if(do_check) {
      res.iters = it;
      res.pres = sqrt(pres2);
      double unorm = sqrt(unorm2);
      if(res.pres < opts.pres_tol) {
        res.status = RefuteStatus::Feasible;
        break;
      }
      double lmin_norm = -1.0;
      if(unorm > 1e-15) {
        cblas_dsymm(CblasColMajor, CblasLeft, CblasLower, n, d,
                    1.0, U.data(), n, B.data(), n, 0.0, tmp_nd.data(), n);
        cblas_dgemm(CblasColMajor, CblasTrans, CblasNoTrans, d, d, n,
                    1.0, B.data(), n, tmp_nd.data(), n, 0.0, BTUB.data(), d);
        for(int j = 0; j < d; ++j)
          for(int i = j + 1; i < d; ++i)
            BTUB[(size_t)j * d + i] = 0.5 * (BTUB[(size_t)j * d + i] + BTUB[(size_t)i * d + j]);
        eig_d.solve(d, BTUB.data(), u_evals.data(), false);
        lmin_norm = u_evals[0] / unorm;
      }
      res.lmin_U = lmin_norm;
      if(opts.verbose)
        fprintf(stderr, "  it=%4d rank=%3d pres=%.3e lmin_U=%+.3e\n",
                it, r, res.pres, lmin_norm);

      if(lmin_norm > 1e-8) {
        if(polish_left < 0 && opts.polish_iter > 0 && it + opts.polish_iter <= opts.max_iter) {
          // Run a short polish window so lmin_U and certified gap grow cleanly
          polish_left = opts.polish_iter;
        } else if(polish_left <= 0) {
          double best_u = md, best_t = 0.0;
          if(certify_dual(n, md, res.gap_HA, HA.data(), U.data(),
                          unorm, lmin_norm, opts.cert_tol, best_u, best_t,
                          Rhat, chol_buf)) {
            res.status = RefuteStatus::Refuted;
            res.cert_lmax = best_u;
            res.cert_t = best_t;
            break;
          }
          // Not yet above cert_tol; continue polishing if iterations remain
          polish_left = opts.check_every;
        }
      }
    }
  }

  // Numerical rank of Y (eigenvalues > 1e-5 * max) and variable marginals X_ii / w_i
  int nrank = 0;
  double pmax = last_r > 0 ? probs[d - 1] : 0.0;
  for(int i = d - last_r; i < d; ++i)
    if(probs[i] > 1e-5 * pmax) ++nrank;
  res.rank = nrank;
  res.marginals.resize(n);
  for(int i = 0; i < n; ++i) res.marginals[i] = S[(size_t)i * n + i] / w[i];

  res.admm_sec = sec_since(t_admm);
  return res;
}
