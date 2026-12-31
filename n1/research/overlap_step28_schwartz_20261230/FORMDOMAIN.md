# The maximal common charge domain from scalar heat losses

[Guide](README.md) · [Smooth vectors](SMOOTH.md) · [Euclidean steps](STEPS.md)

Use the word calculus, shifted adjoint pairings and notation of
[the operator construction](OPERATORS.md). Let $A_{oi}$ run through
the four closed variations $Q_i,R_i$, $i=0,1$. Set
\[
 \mathcal D_q=\bigcap_{o,i}\operatorname{Dom} A_{oi},\qquad
 D_t(u)=\frac{2}{t}\big(\|u\|^2-\|K_t u\|^2\big),\quad t>0.
\]
Here $K_t$ is the Euclidean time step on the Hilbert completion.

## A scalar criterion

[`Calculus.form_domain`, `slope` and `diverges`](ChargeLimit/FormLimit.lean)
give a dichotomy for every Hilbert vector.
If $D_t(u)$ stays bounded along even one sequence decreasing to zero,
then $u\in\mathcal D_q$ and
\[
 \sum_{o,i}\|K_t A_{oi}u\|^2
 \ \le\ D_t(u)\ \le\ \sum_{o,i}\|A_{oi}u\|^2,\qquad
 \lim_{t\downarrow0} D_t(u)=\sum_{o,i}\|A_{oi}u\|^2.
\]
If a single domain condition fails, $D_t(u)$ tends to positive infinity.
The formal hypothesis `FiniteCost` only asks for a bound at arbitrarily
small positive $t$.

Write $L_{oi,t}$ for the bounded regularization of $K_t A_{oi}$.
The [two supporting lines](ChargeLimit/FormSlope.lean) for a word
heat coefficient, first at the right endpoint and then at the left
endpoint of an interior interval, give
\[
  \sum_{o,i}\|L_{oi,t}u\|^2\le D_t(u),\qquad
  D_t(K_su)\le\sum_{o,i}\|L_{oi,s}u\|^2 .
\]
The [passage to arbitrary vectors](ChargeLimit/FormBounds.lean) uses
only continuous maps for $s,t>0$. For a subsequence with $D_t(u)\le M$,
test $L_{oi,t}u$ against words. With $B$ the reflected partner of $A_{oi}$,
\[
 |\langle u,jBx\rangle|\le \sqrt M\,\|jx\|
\]
follows by strong return of $K_tu$ and the paired graph identity.
[Riesz representation](ChargeLimit/FormWeak.lean) and maximality give
membership in all four domains. On these domains $L_{oi,s}u=K_s A_{oi}u$,
so the upper estimate passes to $s=0$. This proves the dichotomy.
In particular $K_su$ approximates $u$ simultaneously in the four graph
norms, and belongs to the common smooth core.

## Weak momentum at the boundary

Any real translation commutes with heat by the group boundary law.
The criterion therefore gives [invariance of the joint domain and the
sum of squared norms](ChargeLimit/FormMotion.lean) without assuming a
homogeneous bracket or separate covariance of a charge.

For $u,v\in\mathcal D_q$ define
\[
  M_{ij}(u,v)=\langle R_i u,R_j v\rangle+\langle Q_j u,Q_i v\rangle .
\]
Then the ordinary complex derivative with respect to the real parameter
exists and satisfies
\[
  -i\left.\frac{d}{dr}\langle u,U(r e_\mu)v\rangle\right|_{r=0}
       =\tfrac14\sum_{j,i}\sigma^\mu_{ji} M_{ij}(u,v).
\]
This statement does not require a strong derivative of either vector.
When $v$ belongs to the generator domain the left side is
$\langle u,P_\mu v\rangle$.

First take $K_t v$ as the second argument. It is smooth, so the
derivative at any $r$ follows by [moving one closed charge at a time](ChargeLimit/FormMatrix.lean).
Commute heat with translation. The second-slot variations become
$K_t A_{oi} U(r e_\mu)v$. By reflection one can move $K_t$ to the first
slot, where it converges strongly on four fixed vectors. The sum of
squares in the second slot is independent of $r$. Hence the scalar
derivatives converge [uniformly on the entire real axis](ChargeLimit/FormUniform.lean).
This justifies [differentiating at the boundary](ChargeLimit/FormDifferential.lean).
[Inverting the coefficients](ChargeLimit/FormInversion.lean) gives the
[mixed anticommutator as a form](ChargeLimit/FormAlgebra.lean).
The [additional chiral test](SMOOTH.md) gives the homogeneous form
on the same domain.

No physical smearing or representation of the signed lattice sequence
is presumed in the proof. Those identifications require further input.
