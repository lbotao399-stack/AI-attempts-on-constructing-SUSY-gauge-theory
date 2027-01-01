# Integrated Wilson density on the actual two-link fiber

[Construction](CONSTRUCTION.md) · [Varying period](JOINT.md) · [Massless coarse marginal](VACUUMSCHUR.md) · [Tree measure](TREEHAAR.md) · [Color insertions](INSERTION.md) · [Ordered rate](GAUGERATE.md) · [Joint estimate](THERMAL.md) · [Schur form](WHITNEY.md) · [Verification](VERIFY.md)

## Statement

Fix any positive lattice period $N$ and any `Paper.IsCutoff`
function $c$. Let $P(t)$ be a coarse SU(2) field through one.
Assume each link matrix is $C^2$ in the real parameter and write its
derivative at zero as $\sum_a A^a_e T_a$ with $T_a=-i\sigma_a/2$.
These are `Thermal.Model.Smooth` and `Tree.Tangent`. No
regularity of a minimizing selection is required. The ordered
product of the three one-parameter turns realizes every $A$.

Write $D_{\beta,c}(V)$ for the full conditional Wilson density at
the two-link products $V$, integrated over the other fine links
with their exact product Haar law. For $K$ the constrained ordered
energy defined by `Whitney.schur`, [`Thermal.Model.integrated`](ChargeLimit/SlideLimit.lean)
proves
\[
 \boxed{\displaystyle
 \lim_{\substack{\beta\to+\infty\\ t\to0,\ t\ne0}}
 \frac{4}{\beta t^2}
 \big(\log D_{\beta,c}(1)-\log D_{\beta,c}(P(t))\big)
 =\frac14\sum_{a=0}^2 K(A^a).}
\]

* `positive` supplies strict positivity for all $\beta$ in one
  neighborhood of $t=0$ at fixed $N,c,P$.
* `fixed_temperature` proves existence of the inner $t$ limit for
  each $\beta>0$. `exact_coefficient` identifies it with
  $\sum_a K(A^a)/4-4C_\beta(0)$, using the
  [finite fluctuation formula](THERMAL.md).
* `Laplace.inner` gives the inner $\beta$ limit for each sufficiently
  small nonzero $t$. `Thermal.Model.agree` proves the displayed
  limit and both iterated limits. No rate relation is imposed
  between $\beta$ and $t$.
* `canonical` and `response` specialize the joint and reversed
  results to every three-color array $A$.

## From the fine links to the hypotheses

1. Choose $D_*=$ `Forest.optimum N A`. Its tree edges vanish and
   its designated last halves equal $A$. On the other edges use
   the three actual Pauli turns at velocity $D_*$. [The path](ChargeLimit/SlidePath.lean)
   with those entries, tree links one and last halves $P(t)$
   has velocity $D_*$, so the Wilson action divided by four has
   small-field coefficient $\kappa=\sum_a K(A^a)/16$.
2. [Left multiplication](ChargeLimit/SlideTranslate.lean) of the
   free variables by those same turns preserves Haar probability
   and sends the background $U_0(F)=\operatorname{fill}(1,F)$ to
   $U_t(F)=\operatorname{path}(t)U_0(F)$. This identity covers every
   link, including the constrained ones. It yields the required
   equality of integrals for each $\beta,t$.
3. [Ambient representatives](ChargeLimit/SlideAmbient.lean)
   use matrix adjoints for inverses and the given smooth function
   of real trace in each plaquette factor. The restrictions to the
   group give exactly the physical energy and cutoff. [Two derivatives](ChargeLimit/SlideDerivative.lean)
   in the path parameter and the [continuous Taylor remainder](ChargeLimit/ResponseContinuous.lean)
   hold jointly with the background. The [cold coefficient](ChargeLimit/SlideCold.lean)
   and the [actual constrained minimum](OPTIMUM.md) supply all
   [variational inputs](ChargeLimit/SlidePhase.lean).
4. Conjugate every link by $1,i\sigma_0,i\sigma_1,i\sigma_2$ in
   turn. [These four conjugations sum to zero](ChargeLimit/SlideTwirl.lean)
   on each traceless velocity. At the corresponding four backgrounds,
   [the derivative](ChargeLimit/SlideColor.lean) is the same linear
   functional applied to these four velocities. The Haar and cold
   weight symmetries [cancel both linear averages](ChargeLimit/SlideCancel.lean),
   including the derivative of the entire cutoff product. This uses
   no derivative of a logarithm at a zero of the cutoff.
5. [`expansion` and `represents`](ChargeLimit/SlideExpansion.lean)
   construct the full data of the [joint estimate](THERMAL.md).
   In particular the latter is applied to the actual integral with
   the paper weight, even for fields far from a small-angle chart.

This controls the leading response of the scalar gauge density for
fixed $N$. Its proof uses constants depending on the volume. The
full coarse signed theory also contains the gluino Berezin factor,
and its marked limits require additional estimates. The theorem
does not establish continuum supersymmetry.
