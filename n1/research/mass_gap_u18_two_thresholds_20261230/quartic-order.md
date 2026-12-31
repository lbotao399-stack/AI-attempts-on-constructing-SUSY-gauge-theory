# Contact terms through dimension six

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · U1.U05, U1.U06, U1.U13 and U1.U18 · adjoint overlap

## The unconditional finite result

Let $R$ be any renormalization in [the lattice statement](../lattice_gap_statement_20261229/LatticeGap/Limit.lean).
At each smearing multi-index its coefficients are gauge-invariant
polynomials in the free algebra of local factors. The weight is twice
the physical dimension. A gluino weighs three, a curvature four and
a derivative two.

For a word of any length, the following are exact equalities of
centered correlation functions. There is no separation or
distinct-site hypothesis on the smears.

| Coefficients or labels | Sites per axis | Ordered prescription giving the ordinary answer |
|---|---:|---|
| Labels of weight at most 8 | $\ge2$ | $R$ |
| Labels of weight at most 11 | $\ge3$ | $R$ |
| Every actual coefficient in `polyDim 12` | $\ge4$ | $R+a^{-3}\Delta R$ |
| Labels of weight at most 12 | $\ge4$ | $R+a^{-3}\Delta R$ |

Here $a$ is the spacing. See [ContactBridge](SectorGap/ContactBridge.lean),
[QuarticWords](SectorGap/QuarticWords.lean) and
[QuarticBridge](SectorGap/QuarticBridge.lean). The last row follows
from the weight bound on the renormalization map. At each period the
number of sites diverges, so `ContactIsLower` on these labels follows
with derivative loss zero. These statements concern ordering **within**
each field. No contraction between different fields is discarded.

### Low-degree terms

The contact operator is the charge matrix at a single site. For two
gluinos its contraction is independent of the links for the cases
needed here. With two derivatives on one factor, a return in two
steps must backtrack, giving $-\delta_{\mu\nu}C/2$. With one derivative
on each factor the transpose reverses that sign. The unitary links
and seam signs both cancel. See [ContactSteps](SectorGap/ContactSteps.lean)
and [ContactKernel](SectorGap/ContactKernel.lean). This fails on a
two-site winding path. For an odd total path length below the side
length a return is impossible, by the sum of the four coordinates
modulo the side length. [OddWalk](SectorGap/OddWalk.lean) covers
three derivatives in particular.

The average of the identity and the three color half turns acts as
the identity on a gauge-invariant input. On a triple it kills
repeated colors. Surviving triples have distinct colors, and a
contraction of two undifferentiated gluinos is then zero. The
remaining single-derivative cases use the absence of a one-step
return. The coefficients of scalar corrections are independent of
the link configuration. Thus the actual expectation subtracts
exactly the difference upon centering. This addresses the finite
contact issue also studied in [#1884](../overlap_contact_is_lower_20261230/).

### A sharp boundary for scalar corrections

At one site in lattice units put
$S=\sum_a\psi_{0a}\psi_{1a}$ and
$T=\sum_a\psi_{1a}\psi_{0a}$ in the given order.
The convention is $C_{01}=-1$. The invariant raw polynomial
$S^2$ lies in `polyDim 12`. Direct evaluation of the original
ordering recursion in the **free** algebra gives

$$
\mathcal O(S^2)=S^2+5S+T+6,\qquad
\mathcal O(S^2-5S-T)=S^2-6.
$$

[SingletMix](SectorGap/SingletMix.lean) keeps both orders.
The difference of the two ordered color-zero bilinear coefficients
of $\mathcal O(S^2)-S^2$ is $4$. In physical units the detector
is $4a^{-6}$, whereas it vanishes on every scalar.
[SingletBoundary](SectorGap/SingletBoundary.lean) proves this for
every positive spacing. This rules out a scalar-only identity on all
weight-twelve polynomials. It is not an obstruction to an asymptotic
statement about the normalized correlators.

### The exact correction

For spin-color indices $p,q,r,s$ write $C_{pq}$ for charge spin
times the color delta. [QuarticTrace](SectorGap/QuarticTrace.lean)
defines a linear map by

$$
\Delta(pqrs)=C_{pq}rs-C_{pr}qs+C_{ps}qr+C_{qr}ps-C_{qs}pr+C_{rs}pq.
$$

This rule applies to four undifferentiated gluinos and is zero
on all other factor words. The two remaining factors stay in their
original order. [QuarticTurn](SectorGap/QuarticTurn.lean) proves
equivariance by orthogonality of the adjoint color rows and separate
linearity. The output has weight six and $\Delta^2=0$. For any
complex $c$, [QuarticCost](SectorGap/QuarticCost.lean) constructs the
renormalization $R_c=R+ca^{-3}\Delta R$ at every smearing index.
The weight drop pays precisely the power in `ren_bound`. Replacing
$c$ by $-c$ undoes the change. The coefficient support in smearing
indices is unchanged. All labels through weight eleven are fixed.

For $c=1$, [QuarticUnits](SectorGap/QuarticUnits.lean) shows that
applying the ordering recursion to the corrected four-factor
polynomial returns the ordinary product minus
$a^{-6}(C_{pq}C_{rs}-C_{pr}C_{qs}+C_{ps}C_{qr})$ times the unit.
[QuarticCompare](SectorGap/QuarticCompare.lean) extends the
comparison linearly to all invariant inputs of weight at most twelve.
Only after proving the scalar independent of the links do we smear
and take the two exact means. No estimate on the size of the scalar
or on the inverse vacuum is used.

## Application to the prescribed fields

[SiteMean](SectorGap/SiteMean.lean) and [MeanSmear](SectorGap/MeanSmear.lean)
identify the one-point functional from the expectation at the
origin of each local coefficient, including at nonzero mass.
Translations preserve the original seam convention. Odd terms have
zero mean. The derivative smearing uses the literal test profiles
and the actual vacuum denominator. [MeanPrescription](SectorGap/MeanPrescription.lean)
uses the massless map, its exact mean, homogeneous generator set,
the specified reflections and $a_0=1/(32\cdot3^m)$. The named plus
field, symmetry, dimension and variation assumptions in `Setup`
remain required. See also the different approach to centering
from estimates in [#2340](../overlap_lattice_centring_20261231/).

[CorrectedWords](SectorGap/CorrectedWords.lean) keeps the ordinary
family, small torus, matching measurements and independent signal
test. The large-torus ordered maps use $R_1$ and their own exact
means. The filled cells, reflection, many-field, rotation, Ward and
remaining programme estimates must hold for that actual prescription.
The correction alone does not prove these estimates.

The full contact comparison is now equivalent to its restriction
to words containing some $(V,f)$ with a supported index $\gamma$
such that $V\notin\mathrm{Label.dim}(12+2|\gamma|)$ and
$R_{iN}(V)_\gamma\notin\mathrm{polyDim}(12)$. This is a condition
on the coefficient at that cutoff. It retains all original bounds,
separations and quantifiers. Higher coefficients remain open
for this prescription. [Grouped derivatives](grouped-derivatives.md)
give a different correction and a sufficient support condition on
the ordinary coefficients at all weights.

[check_contacts.py](check_contacts.py) tests two-step returns,
odd winding, the color projection and the singlet-square obstruction.
It independently enumerates $12^4$ ordered slot quadruples and
checks the inverse in the free algebra and the remaining scalar
after exterior projection. The 768 rotation tests compare raw free
coefficients for the dense adjoint rotation of quaternion $(1,2,3,4)$
after normalization. The Lean identities establish the general result.
