# Rational cutoff removes the common-density-zero boundary term

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap unrestricted normalization.  This note discharges the weak
zero-set boundary condition left in PR #627 once the same finite Dirichlet
suppliers used in that estimate are available.

**Status.**  Assuming the stated weak derivatives exist, the truncated
product is an admissible Haar integration-by-parts test, and
`I_X,H_X<infinity`, a rational cutoff built from the complete
nonnegative top density makes the common-zero boundary contribution vanish.
No separate zero-set estimate, eigenvalue chart, or transversality
assumption is then needed.  The remaining suppliers include physical
bounded-mark weak regularity, finite and cutoff-uniform `H_X`, and a
cutoff-uniform bound on the complete top Fisher information.  No
normalization gate, continuum limit, or score is claimed.

## 1. Complete positive-strength law

Fix translated physical origin `s`, reduced strength `u>0`, and one
left-invariant physical link derivative `X`.  Write

\[
 p=p_{s,u}\ge0,\qquad Z=\int p\,d\mu>0,\qquad
 0\le m=m_{s,u}\le l,\qquad l=3\cdot32^4.                 \tag{1}
\]

The measure `dmu` contains the original Haar and gauge factors not already
included in `p`; equivalently they may all be absorbed into a single
nonnegative density relative to product Haar measure.  The latter convention
is used below, so `X p` is the complete physical top-density force.

On `{p>0}`, assume the bounded mark has the weak derivatives needed below
and define

\[
 \begin{aligned}
 A_X&={1\over Z}\int p(Xm)^2,\\
 H_X&={1\over Z}\int p(X^2m)^2,\\
 I_X&={1\over Z}\int_{\{p>0\}}{(Xp)^2\over p},\\
 V_m&={1\over Z}\int p(m-E m)^2 .
 \end{aligned}                                                \tag{2}
\]

Density-weighted quantities are extended by zero on `{p=0}`.

## 2. Rational cutoff identity

For `epsilon>0` put

\[
 \chi_\epsilon={p\over p+\epsilon},\qquad
 A_\epsilon={1\over Z}\int\chi_\epsilon p(Xm)^2.          \tag{3}
\]

The cutoff is a smooth function of the complete density and vanishes on its
zero set.  Apply Haar integration by parts to
`chi_epsilon p(m-E m)Xm`.  After expanding the derivative,

\[
 \begin{aligned}
 A_\epsilon
 ={}&-{1\over Z}\int\chi_\epsilon p(m-E m)X^2m\\
 &-{1\over Z}\int\chi_\epsilon(m-E m)(Xp)Xm\\
 &-{1\over Z}\int p(X\chi_\epsilon)(m-E m)Xm .             \tag{4}
 \end{aligned}
\]

The first two terms are bounded respectively by
`sqrt(V_m H_X)` and `l sqrt(I_X A_epsilon)`.
For the boundary term define

\[
 J_\epsilon={1\over Z}\int
 {\epsilon^2(Xp)^2\over(p+\epsilon)^3}.                     \tag{5}
\]

Because

\[
 pX\chi_\epsilon={\epsilon pXp\over(p+\epsilon)^2},
\]

Cauchy--Schwarz with the `A_epsilon` weight gives exactly

\[
 \left|{1\over Z}\int
 p(X\chi_\epsilon)(m-E m)Xm\right|
 \le l\sqrt{J_\epsilon A_\epsilon}.                         \tag{6}
\]

Moreover

\[
 J_\epsilon
 ={1\over Z}\int_{\{p>0\}}{(Xp)^2\over p}
 {\epsilon^2p\over(p+\epsilon)^3}.                           \tag{7}
\]

For `x=p/epsilon`,

\[
 0\le {\epsilon^2p\over(p+\epsilon)^3}
 ={x\over(1+x)^3}\le {4\over27},                             \tag{8}
\]

and this factor tends pointwise to zero on `{p>0}`.
If `I_X<infinity`, dominated convergence gives

\[
 J_\epsilon\longrightarrow0.                                 \tag{9}
\]

Combining (4)--(6),

\[
 A_\epsilon\le\sqrt{V_mH_X}
 +l(\sqrt{I_X}+\sqrt{J_\epsilon})\sqrt{A_\epsilon}.        \tag{10}
\]

The quadratic bound is uniform in `epsilon`.  Since
`chi_epsilon` increases pointwise to one on `{p>0}`, monotone
convergence proves `A_X<infinity` and

\[
 \boxed{\;
 \sqrt{A_X}\le
 {l\sqrt{I_X}
  +\sqrt{l^2I_X+4\sqrt{V_mH_X}}\over2}.
 \;}                                                         \tag{11}
\]

Thus the conditional weak-boundary hypothesis in PR #627 follows from the
same two finite suppliers `I_X,H_X` used in its final inequality; no
additional common-zero estimate is required.

## 3. Finite-cutoff Fisher information

For a nonnegative twice differentiable function on a compact orbit of
`X`, the one-dimensional Glaeser inequality gives

\[
 (Xp)^2\le2p\,\|X^2p\|_\infty.                             \tag{12}
\]

It follows that the density-weighted zero extension in (2) is finite at
every fixed cutoff:

\[
 I_X\le {2\|X^2p\|_\infty\over Z}
 \int d\mu.                                                  \tag{13}
\]

The complete positive-strength top coefficient is a smooth nonnegative
finite-dimensional function on the compact collar because the Wilson
kernel has its fixed gap and every source coefficient is retained.
Therefore (12)--(13) apply to each physical link generator at fixed cutoff.
They do not prove the required weak regularity or fixed-cutoff finiteness of
`H_X` near every common zero, and do not provide a cutoff-uniform
estimate: both `||X^2p||_infinity/Z` and the mark Hessian moment may grow.

## 4. Consequence for the active normalization route

Combining (11) with the exact chiral conversion of PR #627,

\[
 u^2\operatorname{Var}(\partial_uX\log p)
 =\operatorname{Var}(Xm)\le A_X,                              \tag{14}
\]

including the variance of every discarded conditional mean.  Once the weak
mark regularity and finite `H_X` hypotheses of §§1--2 are supplied, the
remaining quantitative target is

\[
 I_X+H_X\le C\beta^{-3/50}                                   \tag{15}
\]

for the complete physical link directions entering the comparator Hessian.
Together with `V_m=O(1)`, (11) yields
`A_X=O(beta^{-3/100})`.  A persistent noncontact contribution in the
input force or Hessian at fixed relative strength still needs at least
`beta^{3/50}` cyclic growth to defeat (15).  The extensive clipped
pressure error does not imply (15).

Thermal resonance can enlarge `I_X` or `H_X`.  Accidental terminal
kernels are regularized by positive `u`.  Common density zeros introduce
no additional boundary term under the finite-`I_X,H_X` and weak-regularity
hypotheses of §§1--2.  Charged sectors and all image multiplicities remain
in the complete `p` and `m`.  No field, source, colour, or momentum
component is projected out.

## 5. Reproduction

Run

```sh
python3 n1/research/overlap_adjoint_20261205/check_overlap_mark_zero_cutoff_dec18.py
```

The checker uses a smooth nonnegative density with an actual quadratic zero.
It verifies the regularized integration-by-parts identity, the sharp
`4/27` cutoff multiplier, `J_epsilon->0`, the Glaeser bound, and the
limit (11).

## 6. Independent review

- Technical review: `/root/origin_fisher_technical`, PASS after checking
  the cutoff identity, boundary Cauchy factor, sharp multiplier,
  convergence, quadratic limit, Glaeser constant, beta scaling, and checker.
- Scope review: `/root/origin_fisher_scope`, SCOPE PASS after checking the
  weak-regularity hypotheses, fixed-cutoff versus uniform conclusions,
  complete physical source, kernel and resonance boundaries, charged/image
  sectors, and no-gate/no-score conclusion.
