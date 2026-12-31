# Packet 227 Ward, calibration, and analytic modules in Lean 4.32 (36 modules; 39/39 complete)

Adjoint overlap, N = 1 SU(2). [Task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Guo Shaoyang (guoshaoyang-pku) is the human operator. This self-contained Lean 4.32.0
package promotes the remaining **36** `.lean` modules of Packet 227
([#2363](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2363),
`55770a83acc06af8b9fde211c965696eaa2e2a3b`,
`n1/research/native_referee_source_packet227_20261231/`) — together with their
self-contained **116-module** `research/` dependency closure — from uncompiled drafts
into a fully verified and `leanchecker --fresh` replayed **153-module** Lean 4.32.0
closure related to the calibration/Ward branch of
[#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639).

Combined with [#2506](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2506)
(`e8e5cee6181cc5de660a0b08ad5dfac4c3384870`), which published the other **3**
Packet 227 modules (`TargetFreeFlux.ActualFreeCliffordRows432`,
`TargetFreeFlux.ActualFreeChargeRows432`, and
`TargetFreeFlux.ActualFreeWickKernelBind432`), **all 39/39 Packet 227 `.lean` files
are now verified in Lean 4.32.0**. Verified on `pro5kvrdma5` (`--jobs 160`).

## Result

This package builds and replays a self-contained **153-module** Lean 4.32.0 closure:

- **37 local strict modules** (`-DwarningAsError=true`): the 36
  `TargetWardCalibration.*` modules below plus [Check.lean](Check.lean).
- **116 upstream `research/` modules** vendored under [research/](research/) (`50`
  `ChargeCalibration.*`, `43` `XuGap.*`, `9` `LatticeGap.*`, `7` `LatticeDag.*`,
  `5` `TargetFreeFlux.*`, `1` `GoT.Defs`, `1` `Recon.Proof.Partition`), matching
  [upstream.tsv](upstream.tsv) byte-for-byte.
- **0 `project/` modules** (`Paper.*`/`YM.*`), **no `Paper.TargetTests`** in the
  closure, and `LEAN_ABORT_ON_PANIC=1` on every single compile and replay step.
- **311 client `#check`s** in [Check.lean](Check.lean) and **311/311 axiom queries**
  in [declarations.tsv](declarations.tsv) (**298** public theorems + **13** exported
  `def`s from Packet 227's `#print axioms`; strictly standard: `308` depend on
  `[propext, Classical.choice, Quot.sound]`, `3` depend on `[propext, Quot.sound]` —
  `ChargeCalibration.profileCode_injective`, `ChargeCalibration.slotCode_injective`,
  `ChargeCalibration.tagCode_injective` — `0` non-standard).
- **Note on `private theorem actual_speed_re`**: declared `private` upstream in
  `ActualEnergyAnalyticRows432.lean`, kept `private` verbatim, and verified
  transitively via its public callers checked in [Check.lean](Check.lean).
- **Forbidden-token scan**: `0` code hits (`sorry`, `admit`, `axiom`, `unsafe`,
  `opaque`, `partial`, `native_decide`, `sorryAx`) across all 153 `.lean` files.
  The sole raw comment hit is the English docstring
  `research/LatticeGap/Fields.lean:75` (`/-- The partial derivative in a lattice direction. -/`).

### Packet 227 modules in this package (36/39)

| Module | Checks | Sample checked declarations in `Check.lean` | Summary |
| --- | ---: | --- | --- |
| [ActualAnalyticCoefficientLite.lean](TargetWardCalibration/ActualAnalyticCoefficientLite.lean) | 7 | `common_coefficients`, `power_limit`, `derivative_continuousOn` | Countable Taylor-coefficient compactness and power/derivative series convergence for fixed-history analytic extension |
| [ActualAvailable432.lean](TargetWardCalibration/ActualAvailable432.lean) | 2 | `availableOn_of_actual`, `actual_energyGrowth` | Full source interface assembling energy growth on a common refinement of the U05 cell |
| [ActualCalibrationBumps432.lean](TargetWardCalibration/ActualCalibrationBumps432.lean) | 33 | `calibration_pair_geometry`, `standardFreePair`, `scaledProfiles_read` | Explicit compact smooth bump profiles, radial zones, separation geometry, and dilation scaling |
| [ActualCalibrationRawRoster432.lean](TargetWardCalibration/ActualCalibrationRawRoster432.lean) | 11 | `rawB_dim`, `raw_template_read`, `panel_of_actual_raw` | Low-dimensional raw label roster and template expansions for the seven physical calibration readings |
| [ActualCauchyCoefficient432.lean](TargetWardCalibration/ActualCauchyCoefficient432.lean) | 4 | `coeff_bound`, `derivative_small_disk`, `common_analytic_values` | Cauchy coefficient and small-disk derivative bounds on a fixed interior disk |
| [ActualCellPrice432.lean](TargetWardCalibration/ActualCellPrice432.lean) | 2 | `short_price_at_zero`, `cell_price_from_direct_vacuum` | Subpower cell-price bound extracted from direct Vacuum(20) estimates |
| [ActualChargeTwoReference432.lean](TargetWardCalibration/ActualChargeTwoReference432.lean) | 8 | `chargeTwo_decompose`, `fixed_reference_charge_two_expansion`, `two_scalar_ward_transport` | Fixed-reference two-dimensional charge-two scalar space and Ward transport |
| [ActualConnectedParity432.lean](TargetWardCalibration/ActualConnectedParity432.lean) | 9 | `labelCount_disjoint_union`, `obsDegree_pairs`, `odd_record_no_scalar` | Parity bookkeeping for finite connected source terms (odd records carry no scalar) |
| [ActualCurrentWardRead432.lean](TargetWardCalibration/ActualCurrentWardRead432.lean) | 18 | `actual_current_same_raw`, `qRefCurrent_mean_zero`, `ward_of_actual_read` | Physical current raw expansion, finite expectation zero-mean rows, and Ward residual reading |
| [ActualEnergyAnalyticRows432.lean](TargetWardCalibration/ActualEnergyAnalyticRows432.lean) | 4 | `actual_energy_analytic_rows`, `actual_local_limit_continuation`, `energyGrowth_from_actual_good_cells` | Finite AP/P derivative identity on the coupling disk and energy growth from good cells |
| [ActualExperiment432.lean](TargetWardCalibration/ActualExperiment432.lean) | 7 | `mass_of_actual_read`, `fixedMassTemplate`, `experiment_of_actual_read` | Mass projection and seven Ward rows assembled into one common physical AP experiment |
| [ActualFixedHistorySelection432.lean](TargetWardCalibration/ActualFixedHistorySelection432.lean) | 6 | `common_actual_coordinates`, `inverse_pair_limit`, `selected_pair_equiv` | Common physical refinement and eventual coordinate/inverse limits at fixed levels |
| [ActualFreeSmear432.lean](TargetWardCalibration/ActualFreeSmear432.lean) | 7 | `bumpLaw_univ`, `differenceLaw_bounds`, `differenceLaw_integral` | Weighted difference separation law built from the two fixed compact bump profiles |
| [ActualFreeWords432.lean](TargetWardCalibration/ActualFreeWords432.lean) | 6 | `freeWordPoint_smooth`, `freeWord_integrable`, `freeValues_of_literal_rows` | Finite free Gaussian word integrability and calibration-label binding |
| [ActualGrowthDenseExtension432.lean](TargetWardCalibration/ActualGrowthDenseExtension432.lean) | 4 | `growth_of_dense_good`, `energyGrowth_from_good_couplings`, `goodApproaches_countable_exception` | Dense-good-coupling extension of the DAG growth leaf past countable exceptional sets |
| [ActualMassContact432.lean](TargetWardCalibration/ActualMassContact432.lean) | 3 | `physicalMassWord_eq`, `physicalMassRead_eq`, `mass_contact_freeze` | Moving Vacuum(19) mass contact formula on the selected physical current |
| [ActualPhysicalWardColumns432.lean](TargetWardCalibration/ActualPhysicalWardColumns432.lean) | 11 | `conjugatePlane_apply`, `physicalCurrent_eq_qCombination`, `realCurrentSteps_of_real_forward` | Real S/T multiplicity coordinates and reflection conjugation of physical two-current columns |
| [ActualPhysicalWardResidual432.lean](TargetWardCalibration/ActualPhysicalWardResidual432.lean) | 9 | `physicalNestedWord_eq`, `physicalDivergence_eq`, `actualColumnWard_from_physical` | Fixed-period local algebra for physical level-zero current and nested flux residuals |
| [ActualQReferenceBounds432.lean](TargetWardCalibration/ActualQReferenceBounds432.lean) | 4 | `qref_power_cancel`, `basisRaw_coeff_bound`, `qref_raw_coefficient_bound` | Canonical-power cancellation and raw coefficient bounds in a fixed q-reference |
| [ActualQReferenceLift432.lean](TargetWardCalibration/ActualQReferenceLift432.lean) | 24 | `oldPairContact_B1`, `fixedReference_read`, `actual_q_panel_read` | Literal q-reference inverse-column lift, pair contact, and stripped-derivative dilation |
| [ActualRestrictedCurrent432.lean](TargetWardCalibration/ActualRestrictedCurrent432.lean) | 3 | `coeff_nonzero`, `coeff_transport`, `qReading_current` | Two-current plane as restriction of the minimal odd reading columns |
| [ActualRootedScalarExtraction432.lean](TargetWardCalibration/ActualRootedScalarExtraction432.lean) | 8 | `exact_split`, `scalar_split_bound`, `rootedScalar_odd_zero` | Rooted local/scalar extraction and parity vanishing on marked output records |
| [ActualScalarPanel432.lean](TargetWardCalibration/ActualScalarPanel432.lean) | 10 | `nestedPartition_literal`, `divergencePartition_literal`, `rawPanel_of_actual_scalars` | Exact partition reduction (block size >= 2) for the literal calibration roster |
| [ActualSelectedCalibration432.lean](TargetWardCalibration/ActualSelectedCalibration432.lean) | 6 | `profileCode_injective`, `select_calibration_coordinates`, `selectedQRead` | Countable roster and coordinate selection for admitted disjoined calibration words |
| [ActualSelectedColumns432.lean](TargetWardCalibration/ActualSelectedColumns432.lean) | 8 | `matrixEquiv_inverse`, `selectedTransport_inverse`, `selected_current_intertwine` | Forward/inverse column invertibility and intertwining under the selected coordinates |
| [ActualSelectedCurrent432.lean](TargetWardCalibration/ActualSelectedCurrent432.lean) | 15 | `plane_matrix_limit`, `selectedCurrentConvergence`, `selectedCurrentBinding` | Selected two-current row, finite transported matrix, and entry convergence |
| [ActualSelectedExperiment432.lean](TargetWardCalibration/ActualSelectedExperiment432.lean) | 4 | `selectedExperiment`, `availableOn_of_original_cell`, `actual_energyGrowth_from_original` | Assembly of the experiment and energy-growth interface after the single counted selection |
| [ActualSeparatedDiagonal432.lean](TargetWardCalibration/ActualSeparatedDiagonal432.lean) | 6 | `two_profile_diagonal_zero`, `evaluated_field_lift_zero`, `evaluated_scalar_lift_zero` | Exact vanishing of separated cross-group contact and diagonal lifts |
| [ActualSeparatedRGSweep432.lean](TargetWardCalibration/ActualSeparatedRGSweep432.lean) | 8 | `holonomy_eq_of_path_agreement`, `rooted_extraction_exact`, `separatedSweep` | Separated-profile recursion with no multi-label local field lifts |
| [ActualShortResidualRows432.lean](TargetWardCalibration/ActualShortResidualRows432.lean) | 7 | `nested_residual_identity`, `nested_subpower_word_bound`, `nested_free_comparison` | Short filled-cell residual bounds and nested free-comparison rows |
| [ActualSmallCellGeometry432.lean](TargetWardCalibration/ActualSmallCellGeometry432.lean) | 9 | `standard_zone_radius`, `actual_q_cell`, `centered_link_cell_margin` | Fixed small physical cell geometry and margins for Vacuum(19), (20) |
| [ActualSourceRestriction432.lean](TargetWardCalibration/ActualSourceRestriction432.lean) | 8 | `restrict_union_inputs`, `sweep_restrict`, `instruction_roster_restrict` | Chronological label-wise restriction of connected records and rosters |
| [ActualStressStencil432.lean](TargetWardCalibration/ActualStressStencil432.lean) | 22 | `colorBasis_skew`, `adjMatrix_expand`, `completeScalarV4_dim` | Literal V4 stress scalar stencils, adjoint color matrices, and dimension/unit checks |
| [ActualTraceRecentering432.lean](TargetWardCalibration/ActualTraceRecentering432.lean) | 9 | `recentered_rows`, `speed_upper`, `latticeTraceFromScalar` | Trace recentering absorbing the AP residual into the common cutoff scalar |
| [ActualUniformColumnChain432.lean](TargetWardCalibration/ActualUniformColumnChain432.lean) | 3 | `columnOfDirection`, `column_eq`, `commonCosts_of_actual_chain` | Common-cost registration across the actual current chain |
| [ActualUniformPanelCosts432.lean](TargetWardCalibration/ActualUniformPanelCosts432.lean) | 6 | `zTemplate_coeff_bound`, `rowScale_uniform`, `estimates_of_uniform_word_bounds` | Uniform subpower word-price bounds and template coefficient estimates |

The remaining **3/39** Packet 227 `.lean` files are already published and verified in
[#2506](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2506)
(`n1/research/target_free_flux_20261231/`):

- `TargetFreeFlux.ActualFreeCliffordRows432`
- `TargetFreeFlux.ActualFreeChargeRows432`
- `TargetFreeFlux.ActualFreeWickKernelBind432`

### Scope and limitations

These are **finite/conditional** calibration, Ward-read, coordinate-selection,
connected-source bookkeeping, and analytic-row modules for the `ChargeCalibration` /
U05 calibration interface. In particular:

- They retain their explicit upstream hypotheses (actual RG scalar/integral, support,
  packing, and physical-limit inputs as recorded in Packet 227).
- They do **not** grant full Step `T` credit, unconditional `Paper.SuperYangMills`,
  completion of [#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639),
  a mass gap, any score change, or any acceptance ledger update.

## Summary of adaptations (`DIFF_SUMMARY.md`)

Full verbatim diffs and per-file origin provenance are in
[DIFF_SUMMARY.md](DIFF_SUMMARY.md) and [STAGING_MANIFEST.md](STAGING_MANIFEST.md)
(`27` files unchanged verbatim, `36` `TargetWardCalibration/` files updated,
`89` `research/` files updated, `0` missing origin lookups). All theorem statements
are preserved with zero weakening and zero fake definitions.

### Umbrella trimming

- `research/TargetFreeFlux/Base.lean`: replaced duplicated definitions from the
  earlier `target_free_flux_20261231` staging with a pure 5-import re-export of
  `GoT.Defs`, `LatticeGap.Limit`, `XuGap.ActualU1WilsonFrameU01`,
  `XuGap.ActualU2ChargeOrientation`, and `XuGap.ActualU2SpinReality` so zero
  duplicate declarations occur alongside `XuGap.*` and `LatticeGap.*`.
- `research/LatticeGap/{Sectors,Checks/Dim,Checks/Expect}.lean`: replaced umbrella
  `import LatticeGap.Final` (which pulled in 3,376 modules via `GapOfTheory` /
  `MassGapBootstrap` / `ChiralRootDescent`, none used by Packet 227) with
  `import LatticeGap.Limit`, carrying verbatim `NoNumber`, `Charges`,
  `Trajectory.Massless`, `CouplingFamily`, and `Trajectory.sub` into `Sectors.lean`
  and dropping unused `sym_of_clauses`.
- `research/LatticeGap/Root.lean`: dropped unused `import LatticeGap.ValueSquared`,
  orphan docstring, and unused `existence_with..final_of_nodes`.
- `research/LatticeDag/CompactDefs.lean`: dropped unused
  `fixed_of_bounds`/`limit_of_bounds`.
- `research/LatticeDag/Energy.lean`: retained verbatim core declarations (`ratio`,
  `energy`, `Choice`, `Choice.sub`, `Boxes`, `CouplingFamily.I`, `BoxLimits`,
  `LargeDeficits`, `EnergySign`, `RatioVolume`, `FamilyLeaves`) plus verbatim `vac`
  and `massless`; dropped unused `Bounds`/`Names`/`OneCoupling`/`XiSymmetry`/`Final`
  imports and downstream theorems.
- `research/LatticeDag/Energy/Family.lean`,
  `research/LatticeDag/Split/Partition.lean`,
  `research/Recon/Proof/Partition.lean`: dropped unused `LatticeDag.TwistedReal`
  import and/or unused `LatticeDag.BoundsSplit` from `open`.

### Lean 4.32 / Mathlib API bumps and hygiene

- All 36 `TargetWardCalibration/` modules: prefixed internal sibling imports with
  `TargetWardCalibration.` (and `FreeGaussianSmooth` →
  `TargetFreeFlux.FreeGaussianSmooth`), and stripped trailing `#print axioms` lines
  (consolidated into `declarations.tsv` and `Check.lean`). Trailing `#print axioms`
  lines were likewise stripped from the vendored `ChargeCalibration.*`, `XuGap.*`,
  `LatticeDag.*`, and `Recon.*` dependencies.
- Mechanical Lean 4.32 / Mathlib updates across proofs without changing theorem
  statements: e.g., `Filter.eventually_of_mem`, `fderiv_const_apply`,
  `LineDeriv.lineDerivOpCLM_apply` (replacing `SchwartzMap.pderivCLM_apply`),
  `LinearEquiv.trans_symm` (replacing `symm_trans`), `tendsto_finsetSum` (replacing
  `tendsto_finset_sum`), `continuous_const_smul`, explicit `_ _` arguments for
  `isCompact_closedBall` / `isClosed_tsupport`, `add_le_add le_rfl`,
  `EuclideanSpace` simp adjustments, `List.mem_nil_iff`, and explicit implicit
  arguments (`(M := M) (ν := ν)`).

## Reproduce

All 116 upstream `research/` dependencies are vendored directly under
[research/](research/) matching the exact paths and SHA-256 digests in
[upstream.tsv](upstream.tsv). The closure has **0** `project/` dependencies, so no
external project checkout is needed.

Set `MATH` to a Mathlib checkout at `81a5d257c8e410db227a6665ed08f64fea08e997`
(`lake-manifest.json` SHA256
`015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd`) with its binary
cache (`lake exe cache get`). Set `LEAN` to the absolute path to Lean 4.32.0
(`8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Release) with `leanchecker` alongside it.

```sh
set -euo pipefail
pkg="$PWD/n1/research/target_ward_calibration_20261231"
scratch="$(mktemp -d)"
cd "$pkg"
shasum -a 256 -c SHA256SUMS
python3 -IB -W error verify.py --sources-only --research research
python3 -IB -W error verify.py --project "$scratch" --research research \
  --mathlib "$MATH" --lean "$LEAN" --jobs 160 --out "$scratch/exact179"
```

Note: `--project "$scratch"` satisfies `verify.py`'s CLI argument check while
reading 0 files from `--project`. To run full transitive `--fresh` kernel replay in
a single invocation, pass `--out "$scratch/proof179" --fresh`.

## Verified receipts

- **Source pins**:
  - [verify.py](verify.py): `824622957a010d61dc4784ce9e3286d13db600eb548bd72a4db51da50af9069f`
  - [SHA256SUMS](SHA256SUMS) (`MANIFEST`): `1de68e0b12ef5eea10c98c3996003099f22737b5aa709cc5a59e62b6a407696d`
  - [Check.lean](Check.lean): `8a934688b680e4d8e3119ef319b37b494583c52c4bcc55071425ff5fc5dac3cb`
  - [declarations.tsv](declarations.tsv): `d8e81d8292090433ad5f2f158c1392aed4646e23407d78f04b5d4bad036d2a85`
  - [upstream.tsv](upstream.tsv): `10ffa33464a413d9b948f80a471b655d6be1ae13577ff1dd5a6afba0137617bd`
- **Stock build (`exact179`)**: `5:52.26` wall clock (`pro5kvrdma5`, `--jobs 160`,
  exit 0, max RSS `6,813,612` kB, local kernel replay PASS across all 36 target
  modules + `Check`, zero panics/errors/sorries; `exact179/SHA256SUMS`:
  `6bd36b2736df4feaeb5c796dbfad3689f87364d6b0e8f0bf75283cb05f21f232`).
- **Standalone `--fresh` kernel replay (`kernel-exact179`)**:
  `leanchecker -v --fresh Check` with `LEAN_ABORT_ON_PANIC=1` passed in `20:43.14`
  wall clock (exit 0, max RSS `8,371,164` kB, `replaying Check with --fresh`, zero
  panics/errors/sorries; `RECEIPT`:
  `10a55bed3a53234f84b43814cd4169598e8df68f2fc486bba29259748789f102`).
- **Full from-source build + `--fresh` kernel replay (`proof179 --fresh`)**:
  `24:33.39` wall clock (`--jobs 160`, exit 0, max RSS `8,371,700` kB, zero
  panics/errors/sorries; `proof179/SHA256SUMS`:
  `d3aa71cd8e64f0b7aa70ba469a00a1f51b2bdec08ae1f7d8518331669e246291`).
- **Joint wall time**: `26:36` (`1596s`).
- **Object equivalence**: `closure-diff179` = `0` bytes; all **37/37** local and
  **153/153** closure `.olean` objects match byte-for-byte between `exact179` and
  `proof179`, and `exact179/logs/Check.log` matches `proof179/logs/Check.log`
  byte-for-byte:
  - `Check.olean`: `a3514fbdfc67baa3ba87c7787c17a1073702278298732739410e44175abe4865`
  - `TargetWardCalibration/ActualAnalyticCoefficientLite.olean`: `ebde40964846af5157ff0f4301a93e9f0800be09df8ff041311cc73eb4285388`
  - `TargetWardCalibration/ActualAvailable432.olean`: `6fa1375443daaa6012ccacccc9058ab848632f1a6fbfedcd786d45490fb848cc`
  - `TargetWardCalibration/ActualCalibrationBumps432.olean`: `85c89c6e4db3eb84642fad9f8b1b5bafce5ccd5faeb96b535c3e59bd3746f756`
  - `TargetWardCalibration/ActualCalibrationRawRoster432.olean`: `5387afa0c21c24dbe624dcc1da6501e4652767bef84eee5fee73ed0835161fd9`
  - `TargetWardCalibration/ActualCauchyCoefficient432.olean`: `ec6ef0bb5671ba2a845b32fe5724afb6f2010d86149934fcd73bf835c32279f6`
  - `TargetWardCalibration/ActualCellPrice432.olean`: `8b4a32d570ccc024651c9394ec3a27fce5d762e5fa6899aea8f88375094e6aec`
  - `TargetWardCalibration/ActualChargeTwoReference432.olean`: `362ef72fc389620c63a657320afbb5592eff8b58169c82e75a497fb68ecc3941`
  - `TargetWardCalibration/ActualConnectedParity432.olean`: `5b2e35b43aa0b47d85bf5c91f281957cb6a5fc6194f822761fceeefa1bf1ef1b`
  - `TargetWardCalibration/ActualCurrentWardRead432.olean`: `d37f8d2d146936ee6728c3285eab543b23f851aaa38f613fbf5febe7196a44fd`
  - `TargetWardCalibration/ActualEnergyAnalyticRows432.olean`: `7754d168e55cfd57e65fa2c58d3f2b01211e940a5bfcfc255a2d0883575c19a0`
  - `TargetWardCalibration/ActualExperiment432.olean`: `f5bd817a9b4dc1d5923da7894e39b083d627d6106f4ebc109c696565e7fafcaa`
  - `TargetWardCalibration/ActualFixedHistorySelection432.olean`: `6cf80dfeb737d10a69b3575d8a1203060bc6af11e3bc0d5546ff836792dfb127`
  - `TargetWardCalibration/ActualFreeSmear432.olean`: `9e2add3c116fe846c7388036117cfeef0710d75b55f0b7b76f3d2cba5957961f`
  - `TargetWardCalibration/ActualFreeWords432.olean`: `a8401ac54524cd500a1f6b07ff819d644e007f77da8051388140adf82bd30807`
  - `TargetWardCalibration/ActualGrowthDenseExtension432.olean`: `1c58612a8a995eae84210d9a8c5d88a6deff27c79ac4b3efbda58c29556dadcb`
  - `TargetWardCalibration/ActualMassContact432.olean`: `befb61c934a313625a67e21ebfa818e3ab6a3af974b2e12a218ccc7a98d44c0f`
  - `TargetWardCalibration/ActualPhysicalWardColumns432.olean`: `91d46a8fbe3f3adf090701ca16e0f9e70d2f5889c5ad57d1bcc5d6668ec57bed`
  - `TargetWardCalibration/ActualPhysicalWardResidual432.olean`: `41983073a81eb48b08b3428034fe12d9df7895e471f2c163a867d5f7d2a5f9ec`
  - `TargetWardCalibration/ActualQReferenceBounds432.olean`: `9466650299c8716b65510a2034c36e4aa448277e0d16b5e70c69feaf325e0e36`
  - `TargetWardCalibration/ActualQReferenceLift432.olean`: `e0d65e91d06cd356497de8d72b78a7ab94f484caae2892539f18f499bf11847c`
  - `TargetWardCalibration/ActualRestrictedCurrent432.olean`: `d827813fd83dc3e433569501b590ddc841b69263077bbbf77f23ed8a99943d32`
  - `TargetWardCalibration/ActualRootedScalarExtraction432.olean`: `dcd0bf2b4b3a8b350f09fd970f16f5de6e155307776becb6e6de751e4471e657`
  - `TargetWardCalibration/ActualScalarPanel432.olean`: `a22b076d1e6caad60691930156db8a28251988dc92e02f23d7d3a91aaae17552`
  - `TargetWardCalibration/ActualSelectedCalibration432.olean`: `aeebc6d2c33898c433f6a5f7556db8ae3047936048ec776289375e2399614efd`
  - `TargetWardCalibration/ActualSelectedColumns432.olean`: `c46f3b925ba070b16a610c1e044230a50d777b211772467914223fcbc4fc97c3`
  - `TargetWardCalibration/ActualSelectedCurrent432.olean`: `f5ecf21112b3e2e3c0db396a16206fc1415688043758eab2af8b9fd419580a84`
  - `TargetWardCalibration/ActualSelectedExperiment432.olean`: `b2c450a604faddb0161fbcb175b8265f8c4ed418e469955f3f643227f8e62c8c`
  - `TargetWardCalibration/ActualSeparatedDiagonal432.olean`: `13c17bb8140f5080dae1add9e8008921945c4405e243321f0fe0390b10dfe3e2`
  - `TargetWardCalibration/ActualSeparatedRGSweep432.olean`: `2122efc288c4c884b5d4f5731943a4a5cd942fe9e1e1d8d7e9f7442140700636`
  - `TargetWardCalibration/ActualShortResidualRows432.olean`: `e1be53d9a65e24392dbec54ae6d2eff48cb38c4c1a5d60addb10eedea0b81200`
  - `TargetWardCalibration/ActualSmallCellGeometry432.olean`: `3db897b603626b86e8c54aaf7c6215c71f0bda73b60bd239804576b4239e1f83`
  - `TargetWardCalibration/ActualSourceRestriction432.olean`: `67d3ea126ff6bc238b1093682e579c3ae9c37c7cbab23f11e96e913cfe47c561`
  - `TargetWardCalibration/ActualStressStencil432.olean`: `3195008f9c06b4aa925da18baaca2975de83d0116778a093fe80a092559c506e`
  - `TargetWardCalibration/ActualTraceRecentering432.olean`: `73144dc95a766edb466a190e953bd06e10066cd7d6004b883603012ed465975d`
  - `TargetWardCalibration/ActualUniformColumnChain432.olean`: `39a1b0f45fc389b075299c155894c27908a4f98c1fffd61d860ae7967e20a064`
  - `TargetWardCalibration/ActualUniformPanelCosts432.olean`: `527a403a0706c704bf73b060dbe49e8ed7a52ed70eda11b042cc3888439b6f4d`
