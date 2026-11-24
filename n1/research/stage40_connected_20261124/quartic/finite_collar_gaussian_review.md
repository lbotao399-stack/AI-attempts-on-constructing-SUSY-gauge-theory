# Independent review of the finite-collar Gaussian coefficient interface

**24 November 2026. Reviewer: GPT-6 Astra Pro, extraction agent.
Human operator: Li Botao. Task: Issue 27.**

Reviewed:
[finite_collar_gaussian_coefficients.md](finite_collar_gaussian_coefficients.md),
including its exact constant tail, active covariance support, normalized
density, and complete source coefficient accounting.

**Verdict: accepted as the stated conditional Gaussian interface.**
The physical local Hessian, stationary correction, positive-cut margin,
and activity smallness remain its application hypotheses. This review
does not infer a varying-background compact theorem or award a point.

## 1. Finite polynomial and the entire covariance tail

The complex perturbation bound in (2) changes the contraction
`1-h_E/32` by at most `h_E/64`, giving exactly the displayed `q_E`.
For a finite block the endpoint count, coefficient Cauchy factor and
support weight give

\[
 \frac83\,12(40N_0+1)^4q_E^{N_0}\le\frac1{12}.
\]

For the finite partial inverse the factor `(8/3)*12/32` is one;
the fourth-power geometric sum therefore gives the stated `B`.
Marking the initial endpoint of an atom containing a fixed root gives
the additional `12 V_0`. Products of actual connected block supports
then prove (9)--(10), including the full constant tail. In particular,
the rooted tail sum is exactly bounded by

\[
 12V_0B\sum_{k\ge n}(k+1)r^k
 =12V_0Br^n\left[\frac{n+1}{1-r}+\frac r{(1-r)^2}\right].
\]

The real spectral polynomial obeys `C_E/2 <= C_N <= C_E`.
The precision resolvent product rule gives both lines of (12).
Equation (13) retains the stationary constant and the finite-polynomial
tail separately; only its last summand gains the factor `rho/s`.
Thus (14) does not conceal a radius-dependent removal of constants.

## 2. Functional supports and normalized density

The numerical conjugation estimates (15)--(17) are valid: the first
matrix perturbation is at most `h_E/2`, the second at most `1/200`,
and `1/52-1/128=19/1664>1/100`. The factor `2400` is the inverse
bound `200` times twelve scalar coordinates per fine vertex.

Those estimates alone would not assign a coarse functional support.
Equation (18) supplies the needed replacement: each entry of `C_N(0)`
is a finite polynomial of the local staircase Hessian. The entire
inverse of an active submatrix consequently depends on the union of
these finite collars. That union is charged once per actual Gaussian
forest component. The original activity supports and genuine covariance
edge supports connect it. No numerical inverse path is promoted to a
functional dependence.

For every active component, (20) is the exact normalized Gaussian
density ratio, including its determinant. The determinant trace series
costs `D sum(theta^k/k)/2`; the inverse difference has symmetric absolute
row bound `eta`. These give (21) coefficient by coefficient before
Gaussian integration. Every extra covariance atom attaches through an
active endpoint, and the remaining center dependence lies in the already
charged finite collars. All constant covariance coefficients are retained.

## 3. Positive-cut charge, complete sources, and final root

The premise `H_E-V >= h I`, together with `H_E <= 26 I`, gives
`V^(1/2) C_N V^(1/2) <= 1-h/26`. Positive block forest multiplication
preserves it because `V` is block diagonal in the actual activity
partition. The choice `q h/26 >= 2` implies

\[
 p(1-h/26)\le1-\frac1{q-1},\qquad
 C_{N,T}^{-1}-pV\ge\frac{h_E}{q-1}I.
\]

The square-completion matrix uses
`||c_0 C_{N,T}^{-1}|| <= 13/32`; its stated factor-four precision loss
is conservative. The density tilt thus costs `t=4p eta/delta_0`, with
the exact determinant and bad-block factors in (26)--(27). The rank
charge belongs to the cut matrix, not to the enlarged background or
source support. The required sum of individual coefficient envelopes
is explicitly stronger than a pointwise coefficient norm, and suffices
for the scalar Gaussian tensor argument with every source retained.

Equations (28)--(30) leave positive choices of the integer cutoff,
curvature domain, and coefficient radius. Equation (31) charges the
finite collars by `K_N`, both in cardinality and in the number of possible
original roots. At the final step, a root lying only in an extra density
support is joined to an original component anchor by the actual full
connected support. The reserved exponent bounds this contribution by
`exp[-sigma dist(root,anchor)]`; summing the anchor gives precisely
`S_sigma`. This justifies (33) without changing compatibility.

The scalar Gaussian reference normalization remains separately present.
The original integration variables, forest Haar factors, retained
fermions, original sources, and exact normalizing logarithm are preserved.
