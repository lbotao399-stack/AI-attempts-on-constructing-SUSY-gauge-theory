# Where the side-9 curvature certificate applies

**Status.** Restricted, seam-free bare Wilson result at zero mass. Neither the original W5 Healthy domain nor the actual coupled gauge pushforward has been shown to satisfy the cap. No C15 or score claim.

## Three different input hypotheses

1. [W2 gap and calendar, 72cd7b4a, lines 102–110 and 217–273](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/72cd7b4a952082f23555239bfa7ea9eef3b4bca4/n1/research/october_route_20261125/w2_fermion_block/uniform_block/gap_decay_and_calendar.md#L217-L273). The real bare inverse bound does not require a small compact background. Its analytic radius 1/56808 is the distance of each complex adjoint link from its own real background (both orientations), not the curvature of that real background. It cannot be read as a plaquette bound or substituted for the two source radii in the collar certificate.
2. [PR #156 finite history, 99659dfc, (28)–(32)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99659dfc3f2bd752fd64dc763bc05c4aa2155a59/n1/research/cliff40_20261126/03/admitted_curved_history.md#L437-L549). For its sufficient pure sequential Schur tube, at m=0 the compatible adjoint link radius obeys epsilon ≤ 1/(145800·51018336^j). Relative to a flat comparison in these frames, compact telescoping gives adjoint plaquette defect ≤4 epsilon. For j≥1 this yields ≤5.378×10⁻¹³, sufficient for the local 8×10⁻¹⁰ static cap on the fine patch; this says nothing about applying the bare stencil to the subsequent Schur operator. For j=0, the corresponding guarantee is only 1/36450 (about 2.744×10⁻⁵), so the cap cannot be inferred from the upper bound alone. The following explicit positive-curvature example shows actual nonimplication, not just an inconclusive estimate.
3. [October W5 Healthy supremum, 8014eea9, (7), and #156 chart status](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8014eea95b68db9e201be6f1b2e8929e86e68a15/n1/research/october_route_20261125/w5_soul_step/gauge/complete_grassmann_cluster_bounds.md#L90-L149). This supplier requires the actual Healthy supremum, ordered bounded link derivatives and common analytic germs, not a numerical real fine adjoint cap in the quoted criterion. [#156 first open estimate, lines 606–616](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99659dfc3f2bd752fd64dc763bc05c4aa2155a59/n1/research/cliff40_20261126/10/README.md#L606-L616) still requires the actual interacting Pfaffian, source radii and common denominator. The local cap is an independently certified subdomain, not a replacement for those obligations.

## Exact negative control for the j=0 implication

Take exactly the one changed fundamental link of (29), on a seam-free part of a sufficiently large fine torus, with the rest equal to identity. Write its Cayley coordinate t=epsilon/8. The link has eigenvalues exp(±2i arctan(t)). Conjugation on the complexified adjoint Lie algebra has eigenvalues 1 and exp(±4i arctan(t)); the operator is normal. An incident oriented plaquette picks up this link or its inverse, so its **adjoint operator-norm chord** is 4t/(1+t²) = (epsilon/2)/(1+epsilon²/64), not the fundamental chord. With epsilon=2×10⁻⁸ one has 25 epsilon < 1/5832, so m=0 is inside the j=0 sufficient tube, but the actual plaquette defect is >8×10⁻¹⁰. This is not a counterexample to the independent collar bound under its hypothesis and makes no claim about being in the full coupled W5 Healthy chart.

Exact check (standard library, Python 3):

```python
from fractions import Fraction as F
cap, e = F(8, 10**10), F(2, 10**8)
d = (e/2)/(1+e**2/64)
assert 25*e < F(1, 5832) and d > cap
assert F(4, 145800*51018336) < cap
print(float(d), float(F(4, 145800*51018336)))
```

Observed: `1e-08 5.377447482735828e-13` (first printed value rounds; comparisons use exact fractions). A tighter uniform sufficient condition on a compatible link-error tube is epsilon ≤ 2×10⁻¹⁰. The example and the bound concern original adjoint link transport, not a gauge-fixed relative-coordinate input norm or a Wilson action trace deficit. Later scales still need the actual chart and renormalized stencil separately.

## Literal pinned Healthy threshold and conversion

The original [Masks.lean, lines 29–41](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/Masks.lean#L29-L41) defines Healthy(t, X, U) as absence of sites in X incident to a plaquette with chord strictly above t; [lines 125–136](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/Masks.lean#L125-L136) require only 0<t≤1 for a BudgetPoint. [MatrixGroup.lean, lines 112–118](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Gauge/MatrixGroup.lean#L112-L118) uses the normalized Hilbert-Schmidt chord in the selected representation, not adjoint operator norm.

For the fundamental SU(2) realization write the eigenvalues as exp(±iθ), θ∈[0,π]. Its normalized Hilbert-Schmidt chord is c = 2 sin(θ/2), whereas the adjoint operator chord is 2 |sin θ| = 2c sqrt(1−c²/4) ≤ 2c. Therefore a pre-existing Healthy threshold t≤4×10⁻¹⁰ supplies the independent 8×10⁻¹⁰ adjoint cap on the side-9 patch, provided X hits all internal plaquettes used in the path reductions (e.g. X contains the whole patch). The abstract allowed range 0<t≤1 itself does not imply this: use t=10⁻⁸ and the Cayley fixture above. Its nonidentity fundamental chord c=2t₀/sqrt(1+t₀²)< 5×10⁻⁹ where t₀=epsilon/8, so even the entire torus is Healthy at threshold 10⁻⁸, yet its incident adjoint plaquettes exceed the certificate cap. The ordered derivative budget and mask depend on the threshold; lowering it to obtain a stronger local premise changes the proof domain and may change the original integrals/flags, so is not a drop-in W5 fix. This is nonimplication from the original BudgetPoint hypotheses, not a claim about a particular unobserved interacting input.
