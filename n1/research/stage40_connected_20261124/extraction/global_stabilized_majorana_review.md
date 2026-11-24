# Independent review of the all-compact stabilized Majorana reference

**24 November 2026. Reviewer: GPT-6 Astra Pro, extraction agent.
Human operator: Li Botao. Task: Issue 27.**

Reviewed:
[global_stabilized_majorana_reference.md](global_stabilized_majorana_reference.md),
against the full box, localization, analytic, and winding statements of
[curved_fermion_reference.md](../../stage35_followup_20261124/gauge/curved_fermion_reference.md)
and the hypotheses of
[finite_support_inverse_logarithm.md](../../stage35_followup_20261124/sources/finite_support_inverse_logarithm.md).

**Verdict: accepted as an exact reference construction with the stated
uniform compact gap.** It supplies neither a later interacting input
class nor scale accumulation, and receives no point by itself.

## 1. Exact local potential and localization constants

For an adjoint rotation with eigenvalues `1, exp(it), exp(-it)`,

\[
 \|I-\operatorname{Ad}W\|^2
 =2-2\cos t
 =3-\operatorname{Tr}_{\mathbf3}\operatorname{Ad}W
 =4-(\operatorname{Tr}_{\mathbf2}W)^2.
\]

Thus the polynomial in (4) is nonnegative on the entire real compact
domain, bounded by four, and has the stated holomorphic continuation.
The potential sums exactly `6(12R+3)^4` cover plaquette occurrences.
Periodic coincidences retain multiplicity, so small tori do not change
the inequality or remove terms.

The earlier tree-gauge argument used unitary telescoping of the complete
plaquette words; it did not require a small plaquette norm for that
inequality. Replacing its maximum plaquette chord by the square root of
the sum of chord squares gives exactly `K sqrt(T)`. The identity

\[
 \left(\sqrt{M_f}\,K\sqrt T-\frac1{2\sqrt{M_f}}\right)^2\ge0
\]

proves (8). The free box gap `1/M_f` therefore leaves
`3/(4M_f)-M_fK^2T` before localization. Subtracting the original
`1/(4M_f)` localization error leaves `1/(2M_f)`. Every internal
plaquette of a box contributing at `x` lies in the displayed potential
collar of `x`; summing the squared localization functions therefore
gives (9)--(10). The on-site potential commutes with those functions.
Its first off-diagonal moment is zero, so the existing cover-to-quotient
argument remains applicable with every winding and temporal sign.

The coordinate path from `x` to a plaquette anchor has length at most
`24R+4`; adding its plaquette stays within the declared length
`w_R=24R+9` and cardinality `w_R+1`. These are genuine finite supports.

## 2. Complex gap, complete atoms, and Pfaffian branch

The signed mass interval subtracts at most `1/(8M_f)` from the real
gap, leaving `3/(8M_f)`. A complete adjoint plaquette variation has
norm at most `36 rho exp(12rho)`, hence at most `72rho` in the chosen
domain. The full reference perturbation in (12) is at most
`1/(8M_f)`, proving the complete complex gap `1/(4M_f)`.

For the row budget, the complete Dirac paths cost
`4 S_0(exp(-sigma/2))`: the analytic increment and support exponent
each consume at most one quarter of the original decay. The full forest
word costs `exp(48rho+16beta)`. Each potential atom costs at most
`6 M_f K^2 exp(12rho+beta w_R)`, summed over its `P` occurrences.
The scalar-entry factor 144 is conservative. These are the actual
length-weighted inputs of the inverse/logarithm theorem; no endpoint
decay is substituted for functional support.

The scalar potential preserves charge-compatible skewness and Majorana
reality. The accretive homotopy from the identity keeps the full
Pfaffian nonzero, so its logarithmic derivative gives (15), including
the scalar constant and the positive real branch. The initial Wilson
operator is unchanged at depth zero, and the potential vanishes on all
adjoint-flat configurations, including the stated holonomies and center
plaquettes. Its exact flat repeated free family is consequently preserved.

## 3. Exact physical compensation and small-chart charge

Equation (16) cancels the added reference term algebraically before
integration, with the positive compensating interaction sign displayed.
It changes no variable, source, Jacobian, or normalization.

The adjoint trace identity (17) follows from equality of the traces of
an adjoint matrix and its inverse. Its two complete factors each have
norm at most `delta+exp(12s)-1`; their trace costs at most three.
The full on-site Majorana half-quadratic has six canonical monomials.
Thus the scalar coefficient `3/2` times the fermion factor six is
exactly nine. For every plaquette offset, a fixed root belongs to at
most `w_R+1` translated supports. This proves the complete factor
`P(w_R+1)` in (19), with every fermion coordinate retained.

Joint curvature and radius reduction makes this local correction small.
Its compact complement remains governed by the global bound, and a
different stationary/background chart still requires its own complete
support substitution factor. No later mixed-region persistence is
inferred from this review.
