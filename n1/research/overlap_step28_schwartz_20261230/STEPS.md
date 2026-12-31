# Testing the forward spectrum on Euclidean translations

[Guide](README.md) · [Real translations and tube flows](FLOW.md) ·
[Sharp-time entries](SHARP.md)

## Result

Let $J(t,a)$ be bounded operators on a complex Hilbert space, for $t>0$
and $a\in\mathbb R^3$. Use the following
[Euclidean equations](ChargeLimit/StepAlgebra.lean).
\[
 J(s+t,a+b)=J(s,a)J(t,b),\qquad
 J(t,a)^*=J(t,-a),\qquad \|J(t,a)\|\le1,\qquad
 J(t,0)v\longrightarrow v\quad(t\downarrow0).
\]
There is no separate spatial continuity premise. The key test has two
differences and no derivatives.
\[
 \tag{D}
 \|J(t,a)v-J(t,0)v\|\le \|v-J(t,0)v\|
 \qquad (t>0,\ |a|\le t,\ v\in E).
\]

[`Heat.euclidean_iff`](ChargeLimit/StepCriterion.lean) proves that the equations
and (D) **together are necessary and sufficient** for $J$ to be the spatial
heat steps of a strongly continuous unitary space-time representation with
the [forward distributional spectrum](ChargeLimit/FlowCharacter.lean).
The representation and its analytic extension are constructed.
[`extension_iff`](ChargeLimit/StepCriterion.lean) gives the equivalent
formulation by a nondegenerate holomorphic contraction semigroup on the tube.
[`Matches.unique`](ChargeLimit/StepUnique.lean) proves uniqueness at every
interior point. The open-tube restriction matters because the Lean maps are
total functions.

The third version, [`calculus_iff`](ChargeLimit/StepCriterion.lean), uses
strong recovery and a unital star-algebra representation of the continuous
functions on the one-point compactified forward cone. It requires equality
with $J$ for the explicit time-space symbols below. Zero energy and null
momenta are permitted.

## Proof of sufficiency

1. Take the bicommutant of the positive-time steps. The equations imply
   commutativity. Testing (D) against [each
   character](ChargeLimit/CharacterTest.lean) gives the same inequality for
   the scalar values $z(t,a)$. The converse comparison uses the continuous
   square root of the difference of the squared moduli.
2. Since $z(2t,0)=|z(t,a)|^2$, the amplitude $q(t)=z(t,0)$ is a
   multiplicative contraction on positive times. [`ScalarClock`](ChargeLimit/ScalarClock.lean)
   proves the dichotomy. Either $q$ vanishes at every time, or
   $q(t)=e^{-tH}$ for $H=-\log q(1)\ge0$. Monotonicity and integer
   approximation suffice. In the second case
   [the common phase](ChargeLimit/ScalarStep.lean) $c(a)=z(1,a)/q(1)$
   satisfies $z(t,a)=q(t)c(a)$, $c(a+b)=c(a)c(b)$, $|c(a)|=1$, and
   \[
     |c(a)-1|\le e^{tH}-1\qquad (|a|\le t).
   \]
3. This implies continuity. For $g(r)=c(ra)$, choose $b$ with
   $\int_0^b g\ne0$, possible because the primitive has derivative $1$
   at zero. Then
   $g(r)\int_0^b g=\int_r^{b+r}g$ proves
   [differentiability](ChargeLimit/ScalarAxis.lean). Taking a right
   derivative in the bound gives
   [frequency at most $H|a|$](ChargeLimit/ScalarSpeed.lean) in **each**
   direction. Combining the three coordinate axes and then testing along
   the resulting spatial momentum yields the full Euclidean norm bound.
   Thus [`ScalarStep.classify`](ChargeLimit/ScalarMomentum.lean) gives
   either zero at every positive time or
   \[
     z(t,a)=e^{-tH}e^{-i\mathbf p\cdot a},\qquad
     |\mathbf p|\le H.
   \]
4. Represent the zero case by the point at infinity. A single slice $t=1$
   separates the finite momenta by
   [`phase_injective`](ChargeLimit/SpatialUnique.lean). Its spatial readings
   embed the [compactified cone](ChargeLimit/ClosedMomenta.lean) in a
   product of copies of $\mathbb C$. The character-to-momentum map is
   [continuous](ChargeLimit/StepSpectrum.lean) since each of these readings
   is continuous. This argument also handles characters at infinity.
5. Pull back continuous functions through this map and invert the Gelfand
   transform. [`Equations.represents`](ChargeLimit/StepCalculus.lean) gives
   exact equality at all the Euclidean steps. The [cone
   symbol](ChargeLimit/ConeSymbols.lean) $e^{i p\cdot z}$, set to zero at
   infinity, is holomorphic in the uniform norm for $z$ in the tube.
   Composition gives the operator action. Real translations and the
   spectrum follow by [strong boundary recovery](ChargeLimit/EdgeGroup.lean).

Necessity uses the elementary estimate
$|e^{-i\mathbf p\cdot a}-1|\le |a|\,|\mathbf p|\le tH\le e^{tH}-1$
and [the reverse character comparison](ChargeLimit/EdgeDifference.lean).
Uniqueness first continues the time axis from positive heat, then combines
time and spatial steps to cover real fronts, and finally continues along a
complex line to any point of the tube.

The theorem makes (D) a separate, falsifiable spectral input to the
construction. Reflection symmetry and boundedness alone do not supply the
comparison between spatial momentum and energy.
