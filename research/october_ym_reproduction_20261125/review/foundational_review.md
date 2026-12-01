# Independent AI review: foundational derivations

Task [#112](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112),
`october-pure-reproduction`. Project input:
`682f6360f0271a86f725d44f710d76970e974520`. Human operator: Li Botao.
Reviewer: GPT-6 Astra Pro, `identify_october_source`, distinct from the root
author. Date: 25 November 2026.

Reviewed file: `../foundational_derivations.md`.
SHA-256 after the corrections below:
`0c2f0b82492e6b4eb963841aa660dd88e13108db08f3e11a3334ce33860d226e`.

## Verdict and scope

Accepted as a source-grounded foundational derivation after the corrections
recorded here. The finite normalization, coupling conversion, Casimir
normalization, uniform leading-coupling limit, insertion identity, order of
limits and trace coefficient are consistent with the inspected source.
This is an AI mathematical/source review, not human expert review, a fresh
Lean compilation, or independent verification of all constructive estimates.

## Checks against actual source statements

| Item | Independent check |
|---|---|
| Finite probability law | `PublicWilson.wilsonEnergy` sums over the six unordered direction pairs at each of `l^4` sites. An SU(2) plaquette has real trace in `[-2,2]`; each cost lies in `[0,2]`. Product probability Haar measure gives the displayed partition bounds and normalization for nonnegative beta. No volume-uniform lower bound is inferred. |
| `lgt` conversion | `YMLGTBridge.action_eq` multiplies the public normalized energy by `beta_lgt * (g.n+1)`. `partition_eq` and `law_preserving` transport the denominator and measure too. The SU(2) conversion `beta_lgt = beta_submission/2` is exact for these two action definitions. |
| Source Casimir | `Gauge.Colors` uses `-ReTr(XY)/repDim`. The generators already present in `YM/Examples/SU2.lean` are orthonormal for this convention; their commutators give squared norms `0,4,4` for the adjoint action of one unit generator. `Gauge.minusKilling_sq` and `trace_adjoint` identify the result with `casimir = 8`. No matrix component expansion was added. |
| Actual running, not merely the hatted definition | `History.Selected.running` supplies `History.Running`; the eventual cutoff in scale is chosen before both `N` and `p`, subject to `m <= N`. `Pert.Asymptotics.zeroUp_bound` preserves that uniformity and `b0_normalizes` identifies `2*b0` with `slopeConstant`. `Family.beta N p` is the endpoint `C.path.β N p N`. |
| Conventional coupling limit | Dividing the actual action coefficient by four gives inverse squared conventional coupling. The coefficient's positive limiting slope and divergent logarithmic scale imply that its reciprocal tends to zero, uniformly in volume. The guide now retains both `N,p` in the displayed expressions. |
| Exact recursion | `History.Transfer` gives equality of the complete evaluators and the stated drift bound. Its supplier `Selected.steps` has the required domain `m < N`, now explicitly shown. |
| Local insertion | `OctoberChain.actual_insertion_formula` is the exact definition of `C.O`; `bareCoefficients` composes two finite-cutoff linear equivalences. `every_primary_is_represented` fixes a label working at every site of the given cutoff. Uniform invertibility and continuum nontriviality do not follow from that finite statement. |
| Ordered limits | `WilsonFamily.Converges` first takes the full ultraviolet mesh at each suitable physical volume and then the volume subsequence. The guide's smeared object is now the correct `(YangMills.wilsonFamily C).smear`. The result is the mixed table, not automatically the selected phase. |
| Trace coefficient | `AFSourceBridge.same_center` identifies the source centered stress trace with the OS adapter's scalar. `leading_all_directions` obtains the full punctured-space limit from the source trace theorem, radial identification and continuity of the real part. `canonical_award` gives `3*lieDim/pi^4`; the SU(2) dimension yields `9/pi^4`. Evaluating this constant does not replace the analytic short-distance proof. |

## Corrections applied by this reviewer

1. Added `m < N` to the transfer/drift statement.
2. Replaced the nonexistent `Family.smear` notation by the actual public
   Wilson-family `smear`.
3. Removed spacing-only coupling notation that concealed possible volume
   dependence. The guide now uses `C.beta(N,p)/4` and `4/C.beta(N,p)` directly.
   The conventional reciprocal conversion explicitly assumes positive beta.
4. Added the finite Casimir computation from the source's own SU(2) basis and
   the source Killing-form lemmas, with links to both files.
5. Replaced the file-name shorthand `RawAxis.zeroUp_bound` by its actual
   namespace `Pert.Asymptotics.zeroUp_bound`.
6. Replaced “admitted leading law” by “source theorem's leading law,” avoiding
   confusion with a Lean admission. The guide still distinguishes a source
   theorem from a fresh local compiler receipt.

## Source files inspected

All are from committee pin
`b379615f559643d30b49fb2e05e1efb83d755fc8`, package
`submissions/openai-20261028/`:

- `submission/PublicWilson.lean` and `submission/WilsonBridge.lean`;
- `checks/LGTWilsonBridge.lean` and `checks/CombinedAcceptance.lean`;
- `submission/YM/Gauge/Colors.lean`, `submission/YM/Gauge/Casimir.lean`,
  and `submission/YM/Examples/SU2.lean`;
- `submission/YM/RG/History.lean`, `submission/YM/Lattice/Scale.lean`,
  `submission/YM/Source/Construction.lean`,
  `submission/YM/Pert/Asymptotics/RawAxis.lean`, and
  `submission/HierarchyBridge.lean`;
- `docs/examples/OctoberChain.lean`, `checks/AFSourceBridge.lean`,
  `submission/YM/Trace/Center.lean`, and
  `submission/YM/TraceExtension/Verse/Day.lean`.

Commands performed were source reads and searches and a SHA-256 calculation
of the corrected guide. No theorem compiler was run for this review. The
full ultraviolet estimates and the current official replay retain their
separate status elsewhere in the packet.
