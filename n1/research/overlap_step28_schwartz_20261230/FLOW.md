# The forward cone and holomorphic heat are equivalent

[Back to the construction](README.md) · [Compact spatial rows](POINTS.md) ·
[Word limits](VECTORS.md)

Fix a strongly continuous unitary representation $U$ of space-time translations
on a complex Hilbert space $E$. In `ChargeLimit.Heat` we prove
[`forward_iff` and `core_iff`](ChargeLimit/FlowConverse.lean).
The following conditions are equivalent, with the third available for any
given [differentiable core](ChargeLimit/ConeIff.lean).

1. The translation integrals obey the distributional spectrum condition
   [`Forward`](ChargeLimit/FlowCharacter.lean). Any Schwartz smear whose
   positive-phase integral vanishes at every $p$ in the closed forward cone
   gives zero on each vector.
2. There is an operator-valued [`Flow`](ChargeLimit/HeatFlow.lean) on the open
   future tube, contractive and holomorphic in operator norm, with the
   semigroup law for sums in the tube, such that
   $K(x+i t e_0)v\to U(x)v$ strongly as $t\downarrow0$ for each $x,v$.
3. On the core the generator quadratic form is nonnegative in each of the
   spinor directions of [the Pauli test](ChargeLimit/ConeIff.lean).

[`Realizes.unique`](ChargeLimit/FlowUnique.lean) gives equality at every tube
point for any two such flows. Values assigned outside the tube carry no
content. [`Forward.flow`, `reflected` and `fixed_space`](ChargeLimit/FlowSpectrum.lean)
supply the flow used by the heat reconstruction, the front adjoint identity
and exactly the original translation-fixed subspace. A fixed unit vector gives
the required `UnitEnd`. Multiplicity of the fixed space is unrestricted.

## Constructing the operators

Use the [translation bicommutant](ChargeLimit/Translations.lean). It is a
commutative C*-algebra. A [live character](ChargeLimit/FlowCharacter.lean) is
one detected by a compactly supported smear. Each such character reads the
translations as a wave with some momentum $p$. The half-space tests force this
$p$ into the closed cone. A character missed by the compact smears vanishes on
all Schwartz smears. We give it value zero in the following construction.

For a smooth frequency multiplier $w$ vanishing uniformly at high energy on
the cone, [cut off](ChargeLimit/FlowCut.lean) beyond a ball containing the
allowed momenta up to a chosen energy. The compact multiplier produces a
Schwartz smear with character values approximating the requested ones
uniformly, including on the characters missed by smearing. This gives a
continuous function of the character and hence an [element of the
algebra](ChargeLimit/FlowLift.lean) by the Gelfand isomorphism. On fixed
vectors the element acts by $w(0)$. The Fourier variable has components
$\xi_\mu=\eta_{\mu\mu}p_\mu/(2\pi)$, with time in slot 3.

At $z=x+i y$ in the tube use $e^{i p\cdot z}$, with the Minkowski pairing.
Its norm is at most $\exp(-d p_0)$ for $d=y_0-|\mathbf y|>0$.
[The derivative multiplier](ChargeLimit/FlowDecay.lean) has the same
vanishing property. If both endpoints have margin at least $d$, the
[operator norm Taylor error](ChargeLimit/FlowHolomorphic.lean) is at most
$96\|h\|^2/d^2$. This proves complex Fréchet differentiability with no
choice of momentum basis. Character separation gives multiplication,
contractivity, reflection and real translation covariance.

[`Forward.smear_rate`](ChargeLimit/FlowApproximation.lean) bounds the error
after multiplying a Fourier smear by $K(i t e_0)$ by $2\pi t$ times a first
weighted Schwartz seminorm. The recovered vectors form a closed subspace
by uniform contractivity. An approximate identity gives all of $E$ and
then all the required vertical limits.

## Recovering the spectrum

Start with the vertical limits. Passing to the limit in the semigroup law
yields [translation covariance and joint strong boundary
continuity](ChargeLimit/FlowEdge.lean). Uniqueness from the upper half-plane
on the time axis also applies after commuting with a bounded operator which
commutes with the translations. Thus the [pure heat
operators](ChargeLimit/FlowVertical.lean) belong to the bicommutant.

For a live character $\chi$ with wave $p$, fix $t>0$ and write
$c=\chi(K(i t e_0))$. Extend $\chi$ to a bounded functional $g$ on the whole
operator space by Hahn–Banach. Along each weakly future causal direction $y$,
analytic continuation from real translates gives the [ray
identity](ChargeLimit/FlowRay.lean)
\[
 g(K(i t e_0+i u y))=c\,e^{-u p\cdot y}\qquad(u\ge0).
\]
Only its values on the translation algebra require multiplicativity.
If $c\ne0$, boundedness forces $p\cdot y\ge0$ for every such $y$.
[Self-duality](ChargeLimit/FlowDualCone.lean) includes the vertex and the
null boundary. Consequently $K(i t e_0)A(f)$ vanishes on all characters when
the phase integral of $f$ vanishes on the cone. Separation and strong recovery
at $t=0$ give $A(f)=0$. This argument allows individual heat character
amplitudes to vanish.

## Scope

The theorem identifies exactly the spectral content of the tube dynamics for
a given representation. A construction starting with a lattice carrier still
has to establish the required spectrum or its equivalent tests on that
carrier. Sharp-time form estimates, comparison with the signed limits, and
the Ward and short-distance tests are separate inputs.

## When only the heat action is given

Even the real representation can be reconstructed. A flow is
[nondegenerate](ChargeLimit/EdgeLimit.lean) if every vector returns to itself
as the pure heat tends to zero. For such a flow the front operators acting on
one fixed vector form a Cauchy family uniformly in the real displacement. To
compare two heights use their sum as a common third height and contract the
two errors. [The boundary maps](ChargeLimit/EdgeGroup.lean) obey the group
law. They are contractions with contractive inverses, hence unitary. Uniform
convergence on each vector gives strong continuity. The spectrum, the
adjoint rule and the fixed-space identity now follow from the preceding
theorems. Strong recovery is also necessary for such a real boundary.

For spatial displacement $a$ write $J(t,a)=K(i t e_0+a)$.
Every nondegenerate flow satisfies the [finite-difference
test](ChargeLimit/EdgeDifference.lean)
\[
 \|J(t,a)v-J(t,0)v\|\le\|v-J(t,0)v\|\qquad(t>0,\ |a|\le t).
\]
The scalar inequality uses
$|e^{-i\mathbf p\cdot a}-1|\le |\mathbf p|\,|a|\le t p_0\le e^{t p_0}-1$.
The passage to vector norms is [an exact
equivalence](ChargeLimit/CharacterTest.lean) for a faithfully represented
commutative C*-algebra. One direction factors the difference of the squared
moduli by [a continuous square root](ChargeLimit/CharacterOrder.lean).
The other tests the quadratic form of the operator difference against
characters. Neither direction presupposes diagonalizable operators.
