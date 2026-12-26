# SAT01

SAT01 asks for x in {0,1}^n such that every equation sum_{j in e} x_j = 1 holds
and x_i x_j = 0 for every contradiction (i,j), any two variables of an equation
contradicting each other.  `sat01theta.tex` describes the framework and how NP
problems reduce to it.

## Building

The solver and converters need only a C++20 compiler and no linear algebra
libraries:

    git clone https://github.com/busygin/SAT01.git
    cd SAT01
    make

When cloned without `--recursive`, or with `make NO_QMS=1`, the build uses the
bundled `standalone/bool_vector.{h,cc}` with no dependency on QUALEX-MS or
BLAS/LAPACK.  To also build `sat01qms`, fetch the
[QUALEX-MS](https://github.com/busygin/qualex-ms) submodule (or pass
`QMS=<directory>`):

    git clone --recursive https://github.com/busygin/SAT01.git
    cd SAT01
    make
    make sat01qms

(`git submodule update --init` fetches the submodule in an existing clone.)

## Programs

    sat01 [+/-t] [-d<dir>] [-l<log_file>] [-b<mode>] <sat01_file>

solves an instance, binary (default) or text (`+t`), writing the solution to
`<name>.out`.  Propagation runs unit propagation, the covering (clique)
analysis and the contradiction analysis; the search guesses a variable true and
backtracks to its negation.  `-d<dir>` saves the instance at every guess to
`<dir>/guess<k>_depth<d>.sat01` for analysis, `-l<log_file>` logs every
deduction of propagation, and `-b<mode>` selects the branching heuristic:
`bal` (default; minimum-size equation maximizing sum log(1 + foe-weight), then
max degree and foe-weight), `deg` (alias `v41`; legacy v4.1 max equation
degree, min foe-weight), `mrv` / `mrvf` (restrict to minimum-size equations,
max equation degree, min / max foe-weight), `wdeg` (conflict-weighted equation
size), or `probe` (1-step lookahead and failed-literal elimination on top
minimal equations).

    factor2sat01 <number>          the factoring of a number as <number>.sat01
    hcp2sat01 <hcp_file>           a Hamiltonian cycle problem (TSPLIB format)
    factor_out2sol <out_file>      the factors from a solution of factor2sat01's instance
    sat012clique [-w] [-p] <file>  the instance as a clique problem (see its usage)
    sat01qms [-s] [-m] <file>      QUALEX-MS on the propagated instance, without search
    sat01theta [-l] [-t] [--jam] <file>  matrix-free Lovasz theta / Schrijver theta' refuter
    prime_scan range|sample|list ...     in-memory prime factoring propagation scanner

`sat01qms` runs the full propagation and then QUALEX-MS on the clique problem
left, on the equation wrapper or (`-s`) the standard clique wrapper, with its
stationary points at the radius of a clique of weight m with `-m`; it is built
with `make sat01qms` and needs a LAPACK and a CBLAS (OpenBLAS by default).

`sat01theta` (`make sat01theta`, same LAPACK/CBLAS dependency) runs over-relaxed
matrix-free ADMM on the top eigenspace L_A of H_A to test theta' < m (or
theta < m with `-t`), certifying refutations via Cholesky factorization of
u*I - (H_A - t*R) with u < m; `-l` uses light preprocessing, `--jam` (or
`--gamma G --eps E`) adds a -gamma log det(Y + eps I) barrier to estimate the
smallest-jam dimension dim R* and complementary dual rank W = B^T U B, `--dump
PREFIX` exports B, Y, W, foes, active Schrijver edges, variable names, and
equations to `PREFIX.{bin,meta}`, and `-s [-d D] [-g]` runs backtracking search
with theta'-pruning up to depth D and optional marginal-guided branching.

`prime_scan` (`make prime_scan`, C++20 + pthread only, no BLAS) builds factoring
instances in memory and runs light and full SAT01 propagation across primes in
parallel (`range <lo> <hi>`, `sample <bits> <count>`, or `list <p1> ...`), with
optional `--dim` for exact dim L_A.

`factor.sh <number>` factors a number with these.

## Source files

- `sat01.h`: the instance, variables and equations referring to each other by
  index, so that a state of the solver is a value that can be copied
- `sat01_io.cpp`: the binary and text formats
- `propagation.cpp`: the three analyses and preprocessing
- `pack.cpp`: removal of the assigned variables, merging of twins and of
  duplicate equations
- `search.cpp`: the guesses and backtracking, which keeps the states in memory
- `main.cpp`: the solver's command line
- `standalone/`: self-contained `bool_vector.{h,cc}` fallback for builds
  without `qualex-ms`
- `theta_refute.h`, `theta_refute.cpp`, `sat01theta.cpp`: matrix-free ADMM
  Lovasz theta / Schrijver theta' refuter and `--jam` subspace analyzer
- `prime_scan.cpp`: multi-threaded in-memory prime propagation scanner
