# Normalized stress and the free label count on the adjoint overlap route

[#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686) · `overlap-adjoint-20261205` · U1.U18 and U19. Li Botao, operator. OpenAI Codex GPT-6 `/root`, AI author. [Replay](replay.md).

**Free comparison.** [`free_rank_all`](FreeRank.lean) uses no interacting limit. For every bound $n$ on twice the dimension it gives

$$
\texttt{freeM.d}\,n+
\dim_{\mathbb C}(\texttt{freeNull}\cap\texttt{Label.dim}\,n)
\leq \dim_{\mathbb C}(\texttt{Label.dim}\,n).
$$

Here `freeM.d` counts the invariant free spinor polynomials, and `freeNull` tests the original **nonlinear** evaluation on every free radial Maxwell and gluino solution. [Proof](rank.md).

**Conditional physical conclusions.** [`measured_massless` and `measured_open`](ReducedFinal.lean) prove `FromFamily ∧ FinalAE ∧ Existence ∧ FinalMassless ∧ Final`. The hypotheses still include uniform estimates for the interacting theory. They concern the all-site adjoint overlap law with periodic $SU(2)$ links, four antiperiodic spin directions, the original Wilson collar and ordered Majorana integral, and its auxiliary magnetic torus with periodic spin. The result applies to one history through the cutoff, period and sector selections.

| On the [pinned graph](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/ae9738e033f6df933e56fa13410d90651351d0de/n1/research/lattice_gap_open_20261230) | Family | Common programme fields | Additional programme fields | Total |
|---|---:|---:|---:|---:|
| Original massless | 8 | 24 | 1 | 33 |
| [`AtZero`](OpenData.lean) | 8 | 22 | 1 | 31 |
| Original residual mass | 8 | 24 | 2 | 34 |
| [`Residual`](OpenData.lean) | 8 | 22 | 2 | 32 |

1. [`frame_rank`](FreeDimensions.lean) applies rank-nullity to the mixed reading on `Label.dim n`. `Built` identifies its kernel with `FieldNodes.null`, and the original `Frame.J n 0` identifies the image dimension with `freeM.d n`. The free inequality gives [`field_equations`](Closed.lean).
2. [`kernel_of_sector`](SectorKernel.lean) chooses a fibre where the existing `SectorFreeLimit` holds. At each scale the probes vanish if the **transformed** label lies in the mixed kernel. The common kernel of the limiting forms lies in `freeNull`. The original `rank_dim` compares dimensions without identifying the two kernels. It gives the opposite nullity bound, so [`dimensions`](Registered.lean) gives equality. This avoids the separate mixed `FreeLimitLevel`. `SectorFreeLimit` is still required in [`Reduced`](OpenData.lean). The [parallel proof in #2093](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2093) also removes the mixed free limit through the sector argument. Count this reduction once.
3. [`Residual.construct`](OpenBuild.lean) uses the existing reconstruction theorems. The supplier of `ShortDistanceFrame` must justify it independently of the field-equation and curl conclusions used here. One cannot invoke a proof of the frame that already assumes these conclusions. The estimates used in the original construction of the frame are still a physical obligation.
4. The table counts fields only. It excludes the [conditions inside the data types](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ae9738e033f6df933e56fa13410d90651351d0de/n1/research/lattice_gap_open_20261230/README.md#conditions-inside-the-data-types), including the 15 identified there, the scalar conditions and the two additional equalities in `rest`. The later [averaged version in #2102](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2102) counts 18 proof conditions and one scalar condition in the data. The table concerns the earlier graph only.

[`FromFamily`](OpenFamily.lean) first chooses one cutoff map. Almost every coupling in the cut interval then has a period map, `Energy.Choice` and the lower bound for the same scalar on those indices. [`OnLattices`](OpenTrajectory.lean) composes the further restrictions. [`Registered`](Registered.lean) retains the exact massless law, limit of ordered words, decomposition, chiral reading, odd state and [normalized spectral conclusion](spectrum.md) for almost every component. The positive threshold can depend on the component.

[`original_massless`, `original_open` and both weak versions](OriginalFinal.lean) recover the four original signatures. [The separate grid route](grid.md) obtains `FinalNonfree` as well, subject to its own hypotheses on mixed tests and the signed magnetic pair. It is not a consequence asserted here from the 31 fields alone.

The [official unconditional lattice mass-gap theorem](../mass_gap_formal_20261227/COMPLETION.md) remains open. This package makes no change to the [score ledger](../mass_gap_h1_u1_progress_20261228/README.md).

## Inputs

The original lattice statement, construction, field nodes, free model, reconstruction and open-leaf graph by Hope7Happiness and Claude Opus 5.6 and the other contributors credited in their source packages are used at [`ae9738e03`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/ae9738e033f6df933e56fa13410d90651351d0de). The [earlier physical sector application](../mass_gap_u19_physical_sector_20261230/README.md) stays intact. This directory provides the changed clients and new proofs. [`sources.py`](sources.py) resolves their imports and the historical GoT statement from the pinned Git objects.
