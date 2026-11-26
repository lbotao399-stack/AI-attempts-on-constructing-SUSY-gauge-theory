# Bounded scope audit of the B08 relative-response packet

26 November 2026, 10:48 UTC. Human operator: Li Botao. Reviewer:
ChatGPT, GPT-6 Astra Pro, `b08_new_scope` agent. Scientific main:
`96ed5dd0ef900f1f511f68ef41460427bc97c39f`; previous owned packet:
`0b83f55fcd615546352215349b2bf361a5dc6a58`.

**Accepted at the scopes below; zero milestone credit.** This is a
bounded integration and criterion audit. I authored the Ward-remainder
component, so this document is not its independent mathematical review.
That separate review is by `b08_direct_ward` and the coordinating agent.
The other components have their own author/reviewer records. This audit
does not replace their mathematical proofs or finite replay receipts.

## Frozen criterion and live scope

I read the current main [catalog](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/96ed5dd0ef900f1f511f68ef41460427bc97c39f/n1/milestones/catalog.md),
Git blob `d2a6927ba4f102cfe3b3c1ca5ecd786b27b08886`, and
[assessment](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/96ed5dd0ef900f1f511f68ef41460427bc97c39f/n1/milestones/assessment.json),
blob `e28fe3f28260cc4fa3f0dbc7969bb96ac854e729`.
B08 is open, with zero of its one point earned; the Wilson score is 40.
Its frozen dependencies are B01, C13 and A09. Its full requirement
includes the interacting critical bare trajectory, controlled additive
tuning and the needed locality/source domain.

Live [Issue104](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/104)
was open, last updated `2026-11-25T10:21:50Z`; live
[Issue149](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149)
was open, last updated `2026-11-26T08:44:23Z`. Issue149 concerns the
complete October C15 gate. Its clauses do not add an automatic
full-C15 prerequisite to the original B08 condition. The current PR75
condition at `f88b6b493c9b0122facf9e8e0f131d9263e2319d`, README blob
`d816ea77ee0583dfcd8c400ff978b31adf7b27d1`, explicitly distinguishes
original RC, with `t=N/3` and `g_N^2=K_0/log N`, from variant RC'
at fixed terminal coupling. The packet preserves this distinction.

## Component boundaries checked

| Component | Accepted assertion | Required boundary retained |
|---|---|---|
| [Complete thermal reference](../../free_gram/thermal_gram_bounds.md) | Full identity-reference covariance and its first two real mass derivatives have the stated volume-independent Gram bounds; all thermal modes and all 81 aliases remain. | This is the canonical forest reference, not a bound for arbitrary flat holonomy or the interacting inverse. The explicit flat-holonomy kernel example prevents that enlargement. |
| [Relative Gaussian response](../../relative/relative_gaussian_ward_response.md) | The complete normalized reference Gaussian map is bounded at retained radius two; its first and second mass jets cost `9/8` and `201/32`, including finite replicas. Full source-factor errors then transfer to the original determinant readouts under the explicitly stated error hypotheses. | The actual factorization can be written before or after the full coarse integral, but the needed full interacting factor and jet estimates are not supplied by that identity. The common real jet bounds are not a common complex physical-mass disk. |
| [Original Ward remainder](../complete_ward_remainder.md) | The full nonlinear first-derivative remainder and original point-split cubic have the stated `g^3` bounds under the actual first canonical law at identity coarse center, with all source degrees and explicit raw mass marks. | The leading derivative stays under the same interacting law. The complete conditional kernel Ward mark remains. The physical beta derivative fixes original links and includes all scores and the explicit cubic derivative. No determinant-relative estimate or `g^4` bound follows. |
| [Signed spectral alignment](../../determinant/thermal_alignment_obstruction.md) | The actual full spectral determinant is reorganized exactly. A separate complete thermal example disproves the proposed positivity-only sign/nonvanishing inference, including full spinors, both images and positive contacts. | The auxiliary marks are not original Wilson clover fields, and no negative or zero Wilson determinant is asserted. The actual signed energy-ordering term remains to be controlled. |

The canonical forest/81-path map in the new positive estimates is
distinct from the tagged centered October map. No numerical radius,
gap or source theorem is moved between them without a proved interface.

## Source admission, normalization and quantifiers

Section 7 of the relative-response note uses PR173 science
`94e92ae5657274ee132779de563dae700ac32a1a`, source blob
`4f43d20d6cd9db127f2ba5cfa0c671c7eb46a02c`. Its admitted canonical
source map is not automatically the curvature-dependent physical Ward
tag family. The original Ward tags require their complete source-map
and rooted prices on the same domain. Absolute Ruelle moments and the
new absolute `g^3` defect estimates do not prove that admission.

The new finite-volume conditional source normalization additionally
requires `b V_c/2 < log 2`. It keeps the frozen reference and all joint
mass/coarse hypotheses. It does not prove the original logarithmic
coupling trajectory, permit arbitrary volume at fixed `b`, or cover
the nonadmitted coarse complement. Choosing another `b` changes the
admitted coupling and radii and cannot erase those hypotheses.

The complete common factor `H_lift Z_ref` cancels from the original
mass quotient and its derivative Wronskian. The remaining denominator
is the raw current determinant. The finite-volume conditional partition
floor is a proved consequence under its stated condition; it is not
an additional quantitative physical-partition lower-bound gate for B08.
The older distinction `H_body=3^(-6 V_c) H_lift` remains exact.

The packet claims no interacting critical trajectory, B08 completion,
new official point, complete C15 theorem, conserved renormalized
supercurrent or formal proof-assistant declaration. All original
fields, full source coefficients, contacts, saturation coefficients,
thermal images and compact gauge configurations remain in their stated
identities. Finite verifiers are exact algebra checks, not physical
trajectory certificates. The proof fingerprints and scope-input pins
are recorded in `integration_scope_receipt.json`.
