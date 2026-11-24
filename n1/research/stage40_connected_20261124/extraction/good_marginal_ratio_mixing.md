# Uniform GOOD marginal density ratios and complete coefficient-valued observables

**24 November 2026. Human operator: Li Botao. AI author: GPT-6 Astra Pro,
extraction agent. Actual Wilson first-step GOOD specification.**

This note proves pointwise normalized marginal density-ratio mixing,
uniformly under arbitrary fixed **GOOD** boundary values and arbitrary
additional pinned GOOD variables. It strengthens the derivative covariance
estimate in
[`weighted_good_covariance.md`](../quartic/weighted_good_covariance.md).
It also proves its exact extension to the complete scalar-coefficient
algebra containing every retained and original Majorana source. It does
not invoke a finite-spin complete-analyticity theorem for continuous spins.

## 1. A common conditional family and explicit hypotheses

The independent variables are the complete three-vectors of all nonforest
fine links. Each variable belongs to its original Euclidean ball of
radius `R=g^(-1/8)` in the coordinates `u=g phi`. Let any subset of these
whole link variables be integrated, with every other link variable fixed
at an arbitrary point in its same GOOD ball. No fine spinor matrix is
restricted when a gauge variable is pinned.

The full potential, including the actual normalized gauge block, Haar
Jacobian and positive fine Pfaffian, is denoted by `Phi`. The same argument
applies to any previously permitted positive cut or its complete regional
fine matrix. Suppose its real Hessian on the complete GOOD domain obeys
the weighted covariance theorem with constants `c,alpha>0`:

\[
 \Phi''\ge c\mathbf1,
 \qquad
 |\operatorname{Cov}(f,h)|
 \le\frac2c\sum_{e,e'}e^{-\alpha\operatorname{dist}(e,e')}
      \|\nabla_e f\|_{L^2}\|\nabla_{e'}h\|_{L^2}.             \tag{1}
\]

These estimates also hold for every conditional family just specified.
Indeed its Hessian is the corresponding principal quadratic form of the
same full Hessian, evaluated at the pinned GOOD values; the same lower
bound is retained and the weighted absolute-row commutator sums can only
decrease when the other coordinates are omitted. Its field domain is still a product
of complete balls, so the full boundary argument applies unchanged.

For distinct link labels, use a constant `K` bounding the complete
scalar-coordinate off-link Hessian rows and columns with weight
`exp(alpha dist)`. For the actual flat cut-GOOD family one may take

\[
 K=12801,\qquad c=1/6816,\qquad
 \alpha=1/6979584000.                                        \tag{2}
\]

To verify the row constant, the gauge contribution is at most
`6400 exp(20 lambda)<12800`, and the full fine-Pfaffian contribution
is at most `48 g^2 A_2<1`, at the larger exponent
`lambda=1/(512*2592)`. These are the explicitly checked constants in
the covariance theorem. Since `alpha<=lambda`, they imply the desired
bound. The Haar logarithm is on-site, so it contributes nothing to an
off-link mixed derivative. The statements below are written with `c,alpha`
left visible so the same proof applies when a curved theorem supplies
its own checked values.

## 2. Mixed Hessian of every exact marginal

Choose an integrated set of link variables `I`. Every parameter in the
next calculation is a distinct link outside `I`, fixed inside its GOOD
ball. Define the exact effective scalar function by

\[
 \Phi_{\rm eff}=-\log\int_{I}e^{-\Phi}\prod_{e\in I}d\phi_e.
                                                               \tag{3}
\]

The unimportant positive one-link reference constants may be included in
the integral. Its integration domain is fixed under the parameter changes.
Differentiating this finite compact integral twice gives, for components
`A,B` of two distinct parameter links `x,z`,

\[
 \partial_{x,A}\partial_{z,B}\Phi_{\rm eff}
 =\mathbb E[\Phi''_{xA,zB}]
   -\operatorname{Cov}(\partial_{x,A}\Phi,\partial_{z,B}\Phi).
                                                               \tag{4}
\]

All expectations and normalizers in (4) are those of the same actual
conditional measure on `I`. Since `x,z` are not integrated, the gradients
inside the covariance contain only off-link Hessian entries. Apply (1).
For each summand the triangle inequality gives

\[
 \operatorname{dist}(x,z)
 \le\operatorname{dist}(x,e)+\operatorname{dist}(e,e')
                         +\operatorname{dist}(e',z).

\]

The two endpoint row/column sums are at most `K` each. Consequently

\[
 \left|\partial_{x,A}\partial_{z,B}\Phi_{\rm eff}\right|
 \le\left(K+\frac{2K^2}{c}\right)
              e^{-\alpha\operatorname{dist}(x,z)}.            \tag{5}
\]

There is no additional geometric sum in (5): it is a pointwise endpoint
estimate, and the two entire interior position sums were already paid by
the endpoint Hessian row and column budgets.

The complete three-by-three mixed block has operator norm at most three
times the scalar entry bound. Define its sufficient explicit constant by

\[
 D=3\left(K+\frac{2K^2}{c}\right).
                                                               \tag{6}
\]

Thus `||Phi_eff''(x,z)||<=D exp[-alpha dist(x,z)]` for every such
marginal, every volume, every GOOD boundary value and every allowed cut.
For the checked flat constants (2), the multiplication is exactly

\[
 D=6701447656899.
                                                               \tag{7}
\]

The actual
[`curved_good_covariance.md`](../quartic/curved_good_covariance.md)
subsequently verifies the same off-link bound `K=12801` and (1) on its
declared intrinsic stationary domain with `c=1/13632` and
`alpha=1/13959168000`. The same algebra therefore gives the curved
constant `D=13402895275395`, with all of that theorem's curvature,
coupling and stationary hypotheses retained. Its separate scope review
is [`curved_compact_review.md`](curved_compact_review.md).

## 3. Pointwise normalized marginal density ratios

Let `Lambda` be an arbitrary set of integrated whole link variables and
let `Delta` be a subset whose marginal is retained. Fix the other
variables at GOOD boundary values `tau` or `tau_prime`, differing only
on a set `B` outside `Lambda`. Write the two normalized marginal
densities on `Delta`, relative to the same product Lebesgue measure, as
`p_Delta^tau` and `p_Delta^tau_prime`.

Apply (3) with `I=Lambda minus Delta`. For any two retained values
`xi,xi_prime` in their product of GOOD balls, and the straight paths
between the boundary values, twice integrating (5)–(6) gives

\[
\begin{aligned}
 \bigg|&\log\frac{p_\Delta^\tau(\xi)}
                         {p_\Delta^{\tau'}(\xi)}
       -\log\frac{p_\Delta^\tau(\xi')}
                         {p_\Delta^{\tau'}(\xi')}\bigg|\\
 &\le D\sum_{x\in\Delta,z\in B}
       |\xi_x-\xi_x'|\,|\tau_z-\tau_z'|
                         e^{-\alpha\operatorname{dist}(x,z)}\\
 &\le4R^2D\sum_{x\in\Delta,z\in B}
                         e^{-\alpha\operatorname{dist}(x,z)}.
\end{aligned}                                                   \tag{8}
\]

Every interpolation remains in the same GOOD balls by their convexity.
The normalizing logarithms cancel in the difference between `xi` and
`xi_prime`. This is why the exact marginal normalization must be retained
before taking a supremum.

Denote the last right side of (8) by `epsilon`. The density ratio is
strictly positive and its expectation under `p_Delta^tau_prime` is
exactly one. Its minimum is therefore at most one and its maximum is
at least one. Its logarithmic oscillation bound yields the normalized,
pointwise assertion

\[
 \boxed{
 e^{-\epsilon}\le
       \frac{p_\Delta^\tau(\xi)}{p_\Delta^{\tau'}(\xi)}
       \le e^{\epsilon},\qquad
 \epsilon=4g^{-1/4}D
       \sum_{x\in\Delta,z\in B}e^{-\alpha\operatorname{dist}(x,z)}.}
                                                               \tag{9}
\]

The estimate is uniform over arbitrary GOOD pinning and arbitrary shapes
of `Lambda`. It says nothing about a boundary whose rough values have
been conditioned upon without their own energy cost.

## 4. An explicit logarithmic buffer

Use a fine-vertex cube of radius `r>=1` for the retained marginal and a
cube of radius `2r` for the exterior boundary separation. There are at
most `4(2r+1)^4` oriented link variables in the inner cube. Define the
finite infinite-cover sum

\[
 S_{\alpha/2}=\left(\frac{1+e^{-\alpha/2}}
                         {1-e^{-\alpha/2}}\right)^4.
                                                               \tag{10}
\]

For every link in the inner cube, all changed boundary links outside the
outer cube are at distance at least `r`. Reserving half the exponential
and summing all four orientations gives

\[
 \epsilon\le
 64D S_{\alpha/2}g^{-1/4}(2r+1)^4e^{-\alpha r/2}.              \tag{11}
\]

The bound remains valid on periodic tori by their infinite-cover sum;
if the outer periodic cube covers the full torus there is no changed
boundary and the ratio is exactly one.

For a requested ratio tolerance `0<delta<=1`, the following is one
fully explicit integer choice:

\[
 \boxed{
 r(g,\delta)=\max\!\left\{1,
 \left\lceil\frac8{3\alpha}
 \log\!\left[
  \frac{124416}{\delta}\left(\frac8\alpha\right)^4
               D S_{\alpha/2}g^{-1/4}\right]\right\rceil
 \right\}.}                                                  \tag{12}
\]

Indeed `(2r+1)^4<=81r^4`, and the fourth exponential-series term gives

\[
 r^4\le24\left(\frac8\alpha\right)^4e^{\alpha r/8}.

\]

Inserting these inequalities in (11) gives
`epsilon<=124416 (8/alpha)^4 D S_(alpha/2) g^(-1/4)
exp(-3 alpha r/8)<=delta`. For `delta=1/32`, the constant inside
the logarithm is `3981312 (8/alpha)^4 D S_(alpha/2) g^(-1/4)`.
Formula (12) grows only linearly in `log(1/g)` with displayed constants.
It avoids any discretization of the continuous vector spin space.

## 5. Extension to the complete coefficient algebra

Take the Banach space of complete scalar Taylor/Grassmann coefficient
series at their fixed positive radii, with all declared support labels
retained. Its norm is the absolute sum of all coefficients with those
weights. Multiplication is submultiplicative. The original and retained
source variables are all included; no degree or contact term is removed.

Let `F(xi)` take values in this coefficient space and have supremum norm
at most `M_F` on the real marginal domain. The conditional measures in
this section are the same positive scalar measures used in (9), so
their coefficientwise integrals exist absolutely. The exact ratio bound
first gives the scalar total-variation estimate

\[
 \frac12\int|p_\Delta^\tau-p_\Delta^{\tau'}|
 \le\frac{e^\epsilon-1}{e^\epsilon+1}
 =\tanh(\epsilon/2).

\]

The two endpoints of the ratio interval maximize this expression under
its unit-mean constraint. Integrating every coefficient against the
**same normalized difference** and then using the triangle inequality
gives the full coefficient-valued estimate

\[
 \boxed{
 \|\mathbb E_\tau F-\mathbb E_{\tau'}F\|
 \le2M_F\tanh(\epsilon/2)
 \le M_F\epsilon.}                                          \tag{13}
\]

There is no multiplicative source-dimension factor in (13): every scalar
coefficient is already summed in `M_F`. The bound applies directly to
the complete anchored boundary density and its all-order derivatives in
[`anchored_boundary_density.md`](anchored_boundary_density.md), whenever
their real gauge support is the marginal under comparison. Infinite
absolutely summable support families follow by norm convergence.

If the observable itself depends on the changed boundary, retain the
identity

\[
 \mathbb E_\tau F_\tau-\mathbb E_{\tau'}F_{\tau'}
 =(\mathbb E_\tau-\mathbb E_{\tau'})F_\tau
      +\mathbb E_{\tau'}(F_\tau-F_{\tau'}).
                                                               \tag{14}
\]

The second term is an additional direct observable variation. It cannot
be removed by calling the observable local. Also, commuting analytic
parameters on which the scalar measure itself depends are not frozen
when differentiating a physical generating function: their complete
relative scalar insertion and normalizer must be treated in that
calculation. Equation (13) alone does not supply complex zero-freeness.

For two bounded coefficient-valued observables supported on disjoint
link sets `Delta,B`, condition first on the complete variables in `B`
and keep every other exterior value fixed. Apply (13) to any two such
conditional values and average one of them with its actual law. The
same calculation proves the complete bilinear covariance bound

\[
 \boxed{
 \|\mathbb E[F H]-(\mathbb EF)(\mathbb EH)\|
 \le4g^{-1/4}D\,\|F\|_\infty\|H\|_\infty
       \sum_{x\in\Delta,z\in B}e^{-\alpha\operatorname{dist}(x,z)}.}
                                                               \tag{15}
\]

Products retain their original order; submultiplicativity suffices even
when their full exterior algebra is not commutative. No derivative
bound on the observables is needed in (13) or (15).

## 6. Role in the all-order construction

The actual continuous-spin GOOD family now has a uniform pointwise
normalized density-ratio bound under every GOOD pinning, with an explicit
logarithmic block buffer and an exact complete-coefficient extension.
This is the input for a block contraction or a normalized connected
factorization; it is stronger than the original two-observable
derivative estimate.

A complex perturbation theorem and the resulting all-order connected
tree bounds remain to be proved for the full marked compact expansion.
They are not supplied by citing a discrete finite-spin theorem without
its hypotheses. The full source norm and the remaining gauge normalizers
are retained in the stated interface for that next step.
