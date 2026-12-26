/*****************************************************************************
!!  theta_refute: matrix-free O(n^2 d) Lovasz theta / Schrijver theta'      !!
!!  dual refuter and optimal-jam analyzer for propagated SAT01 instances.   !!
*****************************************************************************/

#ifndef THETA_REFUTE_H
#define THETA_REFUTE_H

#include <string>
#include <vector>
#include "sat01.h"

enum class RefuteStatus {
  Refuted,   // certified lambda_max(H_A - t R) < m (with Cholesky proof)
  Feasible,  // primal witness B Y B^T in A cap K^polar (theta or theta' == m)
  MaxIter    // iteration cap reached without decision
};

struct RefuteOptions {
  bool schrijver = true;     // true: Schrijver theta' (X >= 0 on edges); false: Lovasz theta
  double alpha = 1.85;       // ADMM over-relaxation parameter in (0, 2)
  int max_iter = 2000;       // maximum ADMM iterations
  int check_every = 25;      // certificate / primal residual check cadence
  int polish_iter = 50;      // extra iterations after first lmin_U > 0 to widen certified gap
  double pres_tol = 1e-7;    // primal feasibility stopping tolerance ||Pi_K(B Y B^T)||_F
  double cert_tol = 1e-10;   // minimum relative gap (m - lmax)/m accepted as certified
  double logdet_gamma = 0.0; // >0: -gamma * log det(Y + eps I) barrier for analytic center of F
  double logdet_eps = 1e-7;  // barrier shift eps (typically gamma/eps ~ 1e-3)
  std::string dump_prefix;   // if non-empty, export <prefix>.bin and <prefix>.meta
  bool verbose = false;
};

struct RefuteResult {
  RefuteStatus status = RefuteStatus::MaxIter;
  int n = 0;
  int m = 0;
  int d = 0;                 // dim L_A = multiplicity of lambda_max(H_A) = m
  int iters = 0;
  int rank = 0;              // numerical rank of final Y (evals > 1e-5 * max)
  int rank_pos = 0;          // strictly positive eigenvalues of final Y (dim R* under log-det)
  int dual_rank = 0;         // eigenvalues of (eps/gamma) B^T U B above 0.5 (rank W under log-det)
  double gap_HA = 0.0;       // spectral gap m - lambda_{n-d-1}(H_A)
  double pres = 0.0;         // final primal residual ||Pi_K(B Y B^T)||_F
  double dres = 0.0;         // final step change ||X^k - X^{k-1}||_F
  double lmin_U = 0.0;       // lambda_min(B^T U B) / ||U||_F
  double cert_lmax = 0.0;    // certified upper bound on lambda_max(H_A - t R) via Cholesky
  double cert_t = 0.0;       // step t > 0 achieving cert_lmax
  double setup_sec = 0.0;    // time to build H_A and extract basis B
  double admm_sec = 0.0;     // time in ADMM iterations + certification
  std::vector<double> marginals; // estimated variable probabilities m * X_ii / w_i in [0, 1]
};

// theta_refute() tests whether theta(Gamma, w) < m (schrijver=false) or
// theta'(Gamma, w) < m (schrijver=true) on an already-propagated, packed Sat01
// instance.  On Refuted, cert_lmax < m is independently verified by Cholesky
// factorization of (cert_lmax * I) - (H_A - cert_t * R_hat).  When
// opts.logdet_gamma > 0, ADMM targets the analytic center of the optimal face
// F = {Y >= 0, tr Y = 1, B Y B^T in K^polar}, separating range(Y*) = R* from
// range(B^T U* B) = (R*)^perp with complementary ranks.
RefuteResult theta_refute(const Sat01& sat01, const RefuteOptions& opts = RefuteOptions());

#endif
