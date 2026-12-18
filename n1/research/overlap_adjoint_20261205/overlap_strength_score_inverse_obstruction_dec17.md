# Strength-score inverse obstruction in the complete terminal law

## Scope

This note continues the physical auxiliary-strength flow of
`overlap_strength_fisher_flow_dec17.md`.  It keeps the complete transported
source, every neutral and charged terminal quartet, all image
multiplicities, the changing complete physical-source auxiliary top
density, and the common gauge weight.  No soft probe is introduced.  The
result identifies the sharp loss in the universal separated operator
estimate: the previously isolated factor `a^4` supplies no small-`a`
gain when combined only with a generic cutoff-uniform `O(1)` derivative
moment.

No interacting normalization gate, continuum limit, or score is claimed.

## Exact strength derivative

Fix an origin `s` and a differentiable path of gauge fields, with path
parameter `t`.  Work on the positive-density chart of the body/top
density.  Density-zero configurations remain assigned to the global
bounded-mark fallback of `overlap_flat_circle_budget_dec17.md` (PR #619).
On the positive auxiliary-strength segment put

\[
 H_s=A_{c,s}^{*}A_{c,s},\qquad
 F_{s,u}=u+(1-u)H_s,\qquad 0<u<1.
\]

Here `u=a^2`, and `Tr_q=(1/4)Tr` is the trace over distinct terminal
quartets.  The physical terminal density ratio is

\[
 \log\frac{p_{s,u}}{p_{c,s}}=\operatorname{Tr}_{q}\log F_{s,u}.
\]

Let

\[
 \lambda_s(u)=\partial_t\log p_{s,u}.
\]

For the scalar function

\[
 \frac{1-v}{u+(1-u)v}
\]

the derivative with respect to `v` is exactly

\[
 -\frac{1}{[u+(1-u)v]^2}.
\]

The trace functional calculus therefore gives the complete, noncommutative
identity

\[
 \boxed{\;
 \partial_u\lambda_s(u)
 =-\operatorname{Tr}_{q}\!\left(F_{s,u}^{-2}\,\partial_tH_s\right).
 \;}                                                        \tag{1}
\]

This includes the derivative of the physical density.  It is not a
fixed-law insertion.

## Uniform operator estimate and its exact loss

Let `n` be the full terminal matrix dimension, including quartet
multiplicity.  In an eigenbasis of `H_s`, write its eigenvalues as
`v_i\in[0,1]`.  Since

\[
 \partial_tH_s=(\partial_tA_{c,s})^*A_{c,s}
                 +A_{c,s}^*\partial_tA_{c,s},
\]

one has

\[
 |\langle i,\partial_tH_s i\rangle|
 \le 2\sqrt{v_i}\,\|\partial_tA_{c,s}i\|.
\]

Equation (1) and Cauchy--Schwarz imply

\[
 |\partial_u\lambda_s(u)|
 \le {1\over2}
 \left(\sum_{i=1}^{n}
 {v_i\over[u+(1-u)v_i]^4}\right)^{1/2}
 \|\partial_tA_{c,s}\|_{\rm HS}.                         \tag{2}
\]

Direct differentiation gives the exact maximum

\[
 \max_{0\le v\le1}{v\over[u+(1-u)v]^4}
 =
 \begin{cases}
 {27\over256(1-u)}u^{-3},&0<u\le3/4,\\
 1,&3/4\le u<1.
 \end{cases}                                                 \tag{3}
\]

The first branch is attained at `v=u/[3(1-u)]`; the second is attained at
`v=1`.  The first-branch expression remains an upper bound on the whole
interval.  Consequently

\[
 \boxed{\;
 |\partial_u\lambda_s(u)|
 \le {3\sqrt{3n}\over32\sqrt{1-u}}u^{-3/2}
 \|\partial_tA_{c,s}\|_{\rm HS}.
 \;}                                                        \tag{4}
\]

At a fixed positive safe flat background, use the finite-origin average
from the preceding Fisher-flow note.  If

\[
 R(u)=\operatorname{average}_{s}\|\partial_tA_{c,s}\|_{\rm HS}^{2},
\qquad
 J(u)=\operatorname{Var}_{s}(\partial_u\lambda_s(u)),
\]

then

\[
 J(u)\le {27n\over1024(1-u)}u^{-3}R(u).                    \tag{5}
\]

The Fisher anchor from the preceding note contains `u^2J(u)=a^4J(a^2)`.
The separated estimate (5) therefore leaves

\[
 u^2J(u)\le {27n\over1024(1-u)}u^{-1}R(u).                 \tag{6}
\]

Thus this separated pointwise estimate converts the formal `a^4` factor
into an `a^{-2}` coefficient and supplies no small-`a` gain from a
generic cutoff-uniform `O(1)` bound on `R(u)`.  It does not exclude
closure from a sufficiently small quantitative `R(u)`, a correlated
spectral estimate, or signed covariance cancellation.  Integration over
the common gauge weight remains a later step.

## Sharp scalar-circle test

The exponent in (4) is not an artefact of a loose universal matrix
inequality.  As an algebraic diagnostic, take one quartet with

\[
 A(y)=(1+iy)^{-1},\qquad
 v(y)=|A(y)|^2={1\over1+y^2},
\]

and choose

\[
 u={3\over y^2+4}.
\]

Then `v=u/[3(1-u)]`, exactly the maximizing scale in (3), and

\[
 { |\partial_u\partial_y\log[u+(1-u)v(y)]|\over
   |\partial_yA(y)|}
 ={y(y^2+4)^2\over8(1+y^2)}.                                \tag{7}
\]

Moreover,

\[
 \lim_{y\to\infty}
 u^{3/2}\sqrt{1-u}\,
 { |\partial_u\partial_y\log[u+(1-u)v(y)]|\over
   |\partial_yA(y)|}
 ={3\sqrt3\over8},                                         \tag{8}
\]

which is the constant in (4) after the fourfold quartet Hilbert--Schmidt
normalization.  Hence the `u^{-3/2}` amplitude and `u^{-3}` squared loss
are sharp for the universal terminal-circle estimate.  This fixture does
not prove that the complete Wilson/overlap physical source realizes the
maximizing spectral scale.

## Stress tests

1. **Thermal resonance.**  Equations (1)--(6) make no nonresonance
   assumption.  Resonance is not controlled here and its effect remains
   inside `R(u)`; it cannot improve the worst-case `u^{-3/2}` power of
   the universal separated inequality.
2. **Accidental kernels.**  Every formula is stated at `u>0`, where
   `F_{s,u}\ge u`.  The divergence as `u\downarrow0` records, rather
   than discards, the kernel obstruction.
3. **Charged-sector diagnostic.**  No colour or momentum projection occurs
   in (1)--(6).  The scalar-circle fixture algebraically embeds in a
   charged quartet, so quartet multiplicity alone does not improve the
   universal estimate.  Realization of its maximizing scale by the
   complete physical source is not proved.
4. **Cyclic growth.**  A persistent noncontact contribution still needs
   the previously identified `\beta^{3/50}` cyclic growth at fixed
   relative strength.  The present estimate supplies no such gain and
   cannot be combined with an extensive clipped-pressure error to control
   an individual low quartet.

## Consequence for the active route

A successful use of the chiral Fisher identity must retain at least one of
the following correlations instead of applying (3) pointwise:

\[
 \operatorname{average}_{s}\!\left[
 \|\partial_tA_{c,s}\|_{\rm HS}^{2}
 \sum_i {v_i\over[u+(1-u)v_i]^4}\right],
\]

or a signed finite-origin covariance cancellation in
`2\operatorname{Cov}_{s}(\lambda_s,\partial_u\lambda_s)`.
Equivalently, a one- or two-loop argument needs a bounded remainder that
controls the physical spectral density near `v=u/[3(1-u)]`, not merely
the classical or anomalous dimension of the path derivative.  This is the
precise next local supplier.  An unrestricted normalization proof must
then integrate the correlated quantity against the common complete
auxiliary top law; that interacting integration is not performed here.

## Reproduction

Run

```sh
python3 n1/research/overlap_adjoint_20261205/check_overlap_strength_score_inverse_obstruction_dec17.py
```

The checker verifies (1) by finite differences, both branches of the exact
optimizer in (3), the matrix inequality (2), and the sharp scalar-circle
limit.

## Independent review

- Technical review: `/root/origin_fisher_technical`, PASS after checking
  the noncommutative identity, quartet factor, constants, both optimizer
  branches, scalar sharpness, and checker output.
- Scope review: `/root/origin_fisher_scope`, SCOPE PASS after checking the
  complete physical-source law, density-zero fallback, kernel and resonance
  limitations, charged-sector diagnostic, cyclic-growth warning, and the
  no-gate/no-score conclusion.
