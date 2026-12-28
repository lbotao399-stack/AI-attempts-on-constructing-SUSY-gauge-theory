# Scope review of spin weights and the rotation Ward identity

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 `/root` wrote the proofs.

ACCEPT f4675cb69c93986caed0653df8262b08f6d708d2

Conditional supporting results only. No H1, U1 or scoring decision.

I reviewed the eight additions under `n1/research/mass_gap_formal_20261227/XuGap`
from `18c2a8fe948060dc4ed4fff64d522a77e8138d96` through
[`f4675cb69c93986caed0653df8262b08f6d708d2`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/f4675cb69c93986caed0653df8262b08f6d708d2),
tree `be8e075f8097c9dae0aec7443195bbb4820e58b7`,
`XuGap` subtree `d3339862b0441dee1949213bfb9ba45e4cec14ad`.
All feed `ShellCasimir`. I matched all 29 distinct theorem names and
axiom requests to the supplied direct Lean logs. Only `propext`,
`Classical.choice` and `Quot.sound` appeared. Full replay is separate.

I compared [Kai Xu, arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2),
sections 3–6 and 8 and Appendix B, especially TeX lines 799–815,
897–918, 976–990, 1203–1212, 1541–1605 and 1686–1697, SHA-256
`8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`.

| Source | Git blob |
|---|---|
| [ShellCasimir](XuGap/ShellCasimir.lean) | `7a7409adbefd5883a7253a67b39c6194319e05e1` |
| [SpinLift](XuGap/SpinLift.lean) | `3fd41bc9b694524603f0b8c5e400c2f6c2b99516` |
| [SpinRaySlope](XuGap/SpinRaySlope.lean) | `0b1a32e4fbd46a25f024bd0c9d461bdc34e41c46` |
| [SpinStretch](XuGap/SpinStretch.lean) | `c34c33883c23890d93a2f53f90b1bd4eec459905` |
| [TensorCartan](XuGap/TensorCartan.lean) | `0820856ed03b2966b45ec39aa41caade9bf7298a` |
| [TensorCharges](XuGap/TensorCharges.lean) | `7a20c2bbf05fb210a5bf311abb470d8a813d6ac6` |
| [TensorSlope](XuGap/TensorSlope.lean) | `4e24c57851a70bbb5022ec7693e9e1508efb7b86` |
| [TensorWeights](XuGap/TensorWeights.lean) | `5b12d8ff4341ff080ef385799e646bb57e2ab786` |

## Infinitesimal action and weights

`SpinKinematics.full` supplies a lift of each path value.
`TensorLaw.factors` uses pure-power spanning and covariance on every
copy to give equal field actions for equal spin matrices. This
justifies the initial value and removes dependence on a choice of
lift. Differentiation applies to the actual `R.act` on point fields
against every algebraic linear functional. Finite linear combinations
extend the computation to the entire algebraic field space.

The dotted variation of the spinor contributes only to the
$\bar c$ coefficient of the real directional slope. Differentiating
`R.right` therefore gives commutation with all three left generators
and hence the left Casimir. Invariant fields are killed by each.
The axial component `F.J 0 0` and the reference null derivative
both acquire $e^{z/2}\overline{e^{z/2}}$. Its left slope is $+1/2$.
The derivative acting on a moving field also retains the derivative
of that field.

For the inverse longitudinal boost the exponent is
$(m/2-i)+(n/2-j)$. Grouping equal weights over the finite support of
each field proves `R.Weights` for every rapidity and every matching
lift. The inverse convention agrees with `R.pull`.

## Scope of the rotation input

`reference_charge` identifies the reference action with `F.bar 1`,
the phased dotted minus charge used by the original point multiplet.
Given a point rotation whose action equals the computed diagonal
generator, `TensorLaw.current` and `TensorLaw.left` supply
`LeftCurrent` and `LeftCasimir`. The cohomology Ward identity remains
an input on this route, as in section 8.

`RotationShell.reference` provides an alternative via the earlier
shell theorem. It requires separating probes, the signed Ward laws,
flux normalization and finite-dimensional Wilson truncations.
The identification `a₀` of the shell rotation with the same Cartan
is explicit. Tracelessness of the test velocity alone would not
establish it. The tensor basis, covariance and physical realization
of these data remain assumptions. Dotted multiplicity blocks and
the full gap implication lie outside this increment.

Signed 2026-12-28 08:06 UTC, OpenAI Codex GPT-6 `/root/xugap_review`,
distinct same-family internal AI reviewer of `/root` under Li Botao.
