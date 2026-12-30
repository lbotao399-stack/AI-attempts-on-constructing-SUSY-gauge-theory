# Upstream's merged theorems against the open nodes

Pin: upstream main `6945166f6`, 29 December 2026. Later merges are not covered. All paths start at `n1/research/`.

| Status | Means |
|---|---|
| fits | the node, or its proof from the theorem, was compiled |
| fits with a named hypothesis open | an application was compiled, and the table says what is still missing |
| different object | the theorem is about something else, or assumes what the node must prove |
| nothing found | no theorem was found by the search described below the table |

The compiled applications are in `Map/`. Lean 4.19, `--trust=0`, axioms `propext`, `Classical.choice`, `Quot.sound` only. No status here is a judgement of the
packets themselves: many do what their own statement says, but that is not what the composition needs next.

`OA` = `overlap_adjoint_20261205`, the folder of the paper proofs.

## 1. U01 to U10

| Node | Status | Upstream theorem | What was compiled | What stays open |
|---|---|---|---|---|
| VacuumNonzero (U02) | **fits**, node proved | `actualU2_original_denominator_nonzero`, `mass_gap_u02_original_denominator_20261228/ActualU2OriginalDenominator.lean` (`3d02145f2`) for m = 0; `actual_residual_denominator_positive`, `mass_gap_u1_post_map140_actual_sources_20261229/XuGap/ActualU1ResidualStageDec30.lean` (`673298c4f`) for m > 0; signs from `ActualU2GaugeMass.lean` (`3d02145f2`), `mass_gap_u02_finite_measure_20261228/VacuumSign.lean` (`3b733665d`) | `VacuumNonzero.lean`: `LatticeMap.vacuumNonzero (P) : P.VacuumNonzero`, no hypothesis | nothing |
| Compactness (C1) | **fits with a named hypothesis open** | `originalU05ActualIteratedSelection851`, `mass_gap_u05_actual_common_OS_nonfree_20261229/OriginalU05ActualIteratedSelection851.lean` (`3341582b6`) | `CompactnessPart.lean`: `compactness_countable`. From `Bounds R`: one choice of periods and cutoffs for any countable list of labels and tests | From countable lists to all labels and tests: `corr` is multilinear (needs integrability), labels have a countable basis, and tests with ordered supports have a countable set dense in the seminorms of `Bounds`. `originalU05DenseWordLimit851` (same directory) is the density step for one metric space. No analytic difficulty seen |
| Disintegration (C2) | **fits with a named hypothesis open**, first step only | `actualCommonGraph_exactAbelian`, `mass_gap_u10_actual_common_central_diagonal_20261229/ActualCommonGraphExactAbelian.lean` (`907b05032`) | `Center.lean`: `center_inputs`, upstream's three hypotheses from our clauses `Fields`. `CenterAbelian.lean`: `commutant_commutative`, the bounded operators that commute with all fields of a theory with several vacua commute with each other; `base`, upstream's joint spectrum from the forward cone alone | (1) `Φ` with `FieldPins b Φ` for a mixture. Our bridge proves it only from `SYM T` (`gap_of_theory_20261227/WardProof/FieldsModel.lean`), which contains one vacuum. (2) The decomposition over this algebra: Hilbert spaces, common domain, fields for all labels and tests, charges and Lorentz group in almost every sector |
| Disintegration, projections | read only | `actualCommonCenterPVM_exists`, `mass_gap_u10_actual_concrete_center_PVM_and_cyclic_simple_dec29/ActualCommonCenterPVMCombined.lean` (`59fc0cef0`) | Not applied: 102 more modules. Its hypotheses are the three of `center_inputs` and a dense sequence of vectors | As above. Upstream's README of `..._common_central_diagonal_20261229`: no Lean proof of "the entire measurable direct integral" |
| Disintegration, one sector | different object | `actualRNContinuumFields`, `actualRNSelectedGood`, `actualOriginalPoincareFiber_sameMetadata`, `mass_gap_u10_actual_RN_selected_typed_sector_dec29/` (`66d5dbeea`) | read only | Each takes the matrix entries, the covariance and the rank-one cut of one sector as input. They assemble a sector; they do not produce the family or the average |
| SectorExpansion (C3) | nothing found | | | Our node is delicate: `ShortDistance.remainder` speaks of all shrinking sequences, an uncountable set, so "almost every sector" needs a bound uniform in the test functions |
| SectorContinuation (C4) | nothing found | | | |
| UniformBounds (U03, U04) | nothing found | The packets are inputs to the bound, not a bound on `corr` | | Upstream says the same: `mass_gap_u04_actual_raw_and_primitive_source_20261230/README.md`, "full physical normalized current and Short limit are still open; this archive does not discharge U03" |
| Tie (U05) | different object | `originalU05OSCompletion851` and the other modules in `mass_gap_u05_actual_common_OS_nonfree_20261229/` (`3341582b6`) | read only | Abstract: a Hilbert space from a positive form. No lattice correlation function, no continuation to real time, no labels. Its `SOURCE.md` leaves the reconstruction to the notes |
| NullFields (U05) | nothing found | | | |
| FieldOperators (U06) | different object | `originalU06ActualSmear_adjoint851`, `mass_gap_u06_actual_original_heat_compact_20261229/OriginalU06ActualAdjoint851.lean` (`59425a255`) | `LabelPart.lean`: `dim_mono`, `dim_finite`, `dim_top` of `LabelSpaces` follow from `Tie` and the same facts for `Label.dim` (easy, ours) | Upstream starts from a joint spectrum and a family of smoothed operators. `der_dim`, `star_dim` do not follow from `Tie`; nor does `Fields` |
| GradedLocality (U06) | different object | `actualNativeRow_locality`, `mass_gap_u1_actual_native_shift_locality_20261229/ActualNativeRowShiftLocality.lean` (`5183731d6`); `actualRNGraphLaw_local`, `mass_gap_u10_actual_RN_selected_typed_sector_dec29/ActualCommonRNLocalityClosure.lean` (`66d5dbeea`) | read only | Both assume (anti)commutation before the limit, or for the band entries, and carry it over. The node starts from Euclidean correlation functions, which have no such relation before the limit |
| LorentzRestored | different object | `originalRNMultiplierRep851`, `mass_gap_u06_u10_actual_physical_read_roster_and_group_dec29/OriginalRNMultiplierGroup851.lean` (`dab7a7357`): takes the group action on the whole space as input. `originalU05ConeBandsAssemble851`, `mass_gap_u05_actual_forward_cone_dec29/OriginalU05ConeBandsAssemble851.lean` (`ae5e567dc`): takes \|p\| ≤ b on each energy band as input | read only | No Lean statement found that rotations are restored in the lattice limit |
| FieldsInSectors (U10) | nothing found | | | |

"Nothing found" means: names and statements of all Lean files under `n1/research` at the pin were searched
(`git grep`) for: rank or dimension of a kernel, null field, free symbol; Schwinger function, seminorm bound on correlations;
short distance expansion, coefficients in sectors; tube, continuation, Euclidean points; separating vacuum,
injective field; direct integral, fibre, disintegration. The READMEs of the U03–U06 and U10 packets named above
were read, not every file.

## 2. U10 (energy zero), U11 to U17

`ValueSquared` (C5) is proved, see `LatticeGap/ValueSquared.lean`. It has no upstream number.

| Node | Status | Upstream theorem | Commit | Application |
|---|---|---|---|---|
| VacuumEnergyZero (U10) | **fits with a named hypothesis open** | `originalU05EnergyActualSelection851`, `mass_gap_u05_actual_energy_deficit_selection_20261229/OriginalU05EnergyActualSelection851.lean` | `5779972b7` | `VacuumEnergy.lean`, `LatticeGap.U05.vacuumEnergyZero` |
| StressTranslates (U13) | **fits with a named hypothesis open** | `RaisedStress.profile_fixed`, `RaisedStress.wall_constant`, `mass_gap_formal_20261227/XuGap/{FixedProfile,FixedWall}.lean` | `6747ad9c6` | `StressFromWords.lean`, `LatticeGap.U13.stressCharge` |
| Supercharges (U11), second half | **fits with a named hypothesis open** | `originalU11RawFluxFromActual851`, `mass_gap_u11_actual_word_graph_lower_pauli_20261229/OriginalU11RawFluxFromActual851.lean` | `826652682` | `ChargesFromWords.lean`, `LatticeGap.U11.charges` |
| Curl (U13) | **fits with a named hypothesis open** | `CurlLine.primitive`, `overlap_adjoint_20261205/CommonRing/CurlLine.lean` | `871fd006d` | `CurlFromLine.lean`, `LatticeGap.U13curl.curlExact` |
| RotationsOnCohomology (no number) | different object | `RotationShell.point_rotation`, `mass_gap_formal_20261227/XuGap/RotationCollision.lean` | `b98f09ae0` | none |
| Ring (U13) | different object | `actual_neutral_exact_from_shells`, `mass_gap_u1_actual_full_ring_energy_source_20261229/NativeRingNeutralRank947.lean`; `rotated_primitive`, `overlap_adjoint_20261205/CommonRing/RotationExact.lean` | `0e1ec495f`; `871fd006d` | none |
| CurrentMultiplet (U12, U13) | different object | `stressFromCurrent.blocks`, `overlap_adjoint_20261205/CommonRing/CurrentStress.lean`; `mass_gap_u1_actual_raw_faithful_point_multiplet_20261229/ActualRawPointMultiplet.lean` | `871fd006d`; `fc16a1f5b` | none |
| AnomalyNonzero (U12) | different object | `MultipletChart.anomaly_nonzero`, `mass_gap_formal_20261227/XuGap/ChartOrbit.lean`; `MultipletLabels.anomaly`, `XuGap/MultipletCurrents.lean` | `05c75bd65`; `e4bdc37ea` | none |
| Expansion (U13) | different object | `ShortExpansion`, `mass_gap_formal_20261227/XuGap/ShortExpansion.lean`, and its constructor in `XuGap/WindowExpansion.lean` | `7e9452237`; `9d1e486c5` | none |

### Open hypotheses of the four applications

- **VacuumEnergyZero.** `read`: every expectation in `EnergyZero` is, along each Selection, the limit of a constant times
  the finite energy `e`. Also the inputs of the upstream theorem itself: trace bound, recursion, exponential moments of the
  history, bounds of the negative part of `e`. The conclusion chooses coupling and periods: `∃ ns x, … (P ns x).VacuumEnergyZero`.
- **StressTranslates.** `StressWords T`: for one fixed time profile, the matrix elements between local vectors of
  `[T(profile_t) − P_ν, φ_V(h)]` are smaller than any `ε` for some arbitrarily large `t`. Also `Θ` even. `Fields`,
  `Locality` and `∂Θ = 0` come from other nodes.
- **Supercharges.** `WordCharges T a`: a space of words that reads onto the local vectors, with `p, q, q̄` that satisfy the
  algebra and the adjoint relations on words. These are the Ward identities of the lattice limit. Given: operators with
  `charge_star`, `charge_vacuum`, `charge_anti`, `charge_mixed`. **Not given:** `charge_lor`, `variation`, and the whole
  first half `LabelCharges`.
- **Curl.** `Input T`: a `CurlLine T.L` with `bar 0 = δb 1`, `bar 1 = δb 0` and `R` the curl of the axial current
  (contains the multiplicity one of Curl Thm 1(a)); `δb 0 (δb 1 χ) ≠ 0` (Curl Thm 1(b), the step with the anomaly);
  dimension and weights of `δb 1 χ`; `δb 1` commutes with derivatives. `Multiplet T` comes from CurrentMultiplet.
  `OA/CommonRing/ThinCurrent.lean` has the anomaly `cX ≠ 0` as a field; it was read, not compiled here.

### Why the others do not fit

- **RotationsOnCohomology.** Upstream: one infinitesimal left rotation of a closed label is exact, given a
  `RotationShell` (contour and expansion data). Ours: finite rotations, with a primitive in the next dimension. Passing to
  the group and keeping the dimension bound are both missing. It is the closest statement, not a proof of the node.
- **Ring.** Upstream has finite-dimensional steps of Ring Lemma 5 (rank of the neutral block, averaging over rotations).
  Our node is the relation of the short-distance coefficients of `φ φ` with the number `ξ`.
- **CurrentMultiplet.** `CurrentStress` builds the stress tensor from given supercurrents; `ActualRawPointMultiplet` takes
  the multiplet identities as hypotheses. `mass_gap_u12_native_measured_ward_20261229` treats identities at finite cutoff
  (README and statements read). No theorem gives the multiplet for limit fields.
- **AnomalyNonzero.** Both upstream theorems read `cX ≠ 0` off a field (`fz.nonzero`) of the multiplet structure they are
  given, so it is assumed, not proved. In a search for `anomaly` and `cX … ≠ 0` in the theorem names and statements of all
  Lean files under `n1/research`, every other relevant hit has it as a hypothesis. The proof is on paper only (Algebra Thm 3).
- **Expansion.** `ShortExpansion` is an operator expansion along one ray, with an exponentially small remainder (a power of
  the distance) after an energy cut. This is close in form to our `remainder`. But `WindowExpansion.lean` and
  `ActualTaggedOriginalEnergyUnit851.lean` (`b7c7632fd`) build it from an assumed expansion of point products with an
  energy-weighted error (`hEnergy` in the latter). That assumption is the content of our node, so upstream consumes the
  node. Upstream also has no coefficients for all pairs of points and labels, and no covariance.

The other `u06_u10`, `u11` directories (selected charge fields, heat Ward, supercharge domains, common diagonal) were read
at README level: their physical inputs are explicit hypotheses and none is derived from the lattice limit.

One of our nodes says more than its source: `StressTranslates` is about all local fields, while Stress Theorem 1 (8) is about the fields
of the current multiplet. The Sector note §2 states the general case, but no note writes its proof.

### U14 to U17

`MG` = `mass_gap_20261227`. No node here follows from a merged theorem. The notes and the `Magnetic*` files have gluino mass zero;
for a mass `m > 0` we found no source for `PairSaturation`, on paper or in Lean.

| Node | Status | Upstream theorem | Commit | Application |
|---|---|---|---|---|
| FourModes (U14) | different object (read only; the parts for our operator exist) | `XuGap.MagneticGrid.dirac_estimates`, `OA/NativeGrid/DiracKernel.lean`; `centeredFine`, `OA/MagneticSector/WideBand.lean`; `fine_blocks`, `OA/MagneticFine/FinePlus.lean` | `136cd7563`; `501d14c3a`; `433b1b323` | none: 1253 modules (133,000 lines) to compile |
| PairSaturation (U15) | different object | `held_ratio`, `OA/MagneticSource/HeldLower.lean`; `quotient_interval`, `OA/MagneticTest/JetBounds.lean`; `magnetic_positive`, `OA/MagneticSector/WideOriginal.lean`; `ActualPair9CutoffSource.lower`, `mass_gap_actual_safe_geometry_and_marked_pair_registration_20261229/NativeGWActualPair9OrderedFixedSource947.lean` | `25f786f01`; `07af070ba`; `501d14c3a`; `1bbacd816` | none: 534 modules for `HeldLower`, 1259 for `WideOriginal`, 297 for `...FixedSource947` |
| PeriodicFunctional (U16) | **fits with a named hypothesis open**, first step only | `bounded_complex_tests`, `mass_gap_u1_native_functional_ordered_budget_20261229/NativeFunctionalBoundedTests947.lean` | `2b7858abb` | `PeriodicExtraction.lean`, `LatticeGap.U16.periodic_extraction` |
| AuxiliaryTransfer (U17) | **fits with a named hypothesis open**, last step only | `actual_rotated_scalar_equal`, `mass_gap_u1_native_same_sector_scalar_20261229/NativeWardScalar947.lean` | `958d1cada` | `TransferScalar.lean`, `LatticeGap.U17.auxiliaryTransfer` |
| PlusField | nothing found | | | |
| EuclideanSymmetry | nothing found as a whole | One clause, `ChargeFour.exact`, is close to `NeutralShell.exactness`, `OA/CommonRing/NeutralShell.lean`, where the ranks that give exactness are structure fields | `871fd006d` | none |
| TwoPointIsXi | different object | `flux_square`, `OA/PhysicalSelection/FluxSquare.lean` | `ee745d4f0` | none: 183 modules |

#### Open hypotheses of the two applications

- **PeriodicFunctional.** Proved: if each of countably many words of P is bounded for all large periods and cutoffs, then one choice `q, e` makes all
  of them converge, and all limits of A are kept. Open: the bound itself; the step from countably many words to all words and tests; `Rules` and
  `Periodic` for the limit; that the limit depends only on the labels of A; `CommonExpansion`; `PlusInP`. These are the content of the note.
- **AuxiliaryTransfer.** Proved: `AuxiliaryTransfer` follows from `ShellInput`. This is only the linear algebra at the end of MG Nonvanishing §3. Open in
  `ShellInput`: the pair in P is a constant `ξP` ((5), (6)); the mean value in P of a `δb 0` variation is zero ((5)); expansion coefficients that are
  covariant and closed up to an error that tends to zero ((8), (10)); a finite average over rotations and charges (compact groups, no physics).
  The third clause should follow from `CommonExpansion` and the Ward identities of A. We did not prove that.
- A better target for the next step: `SeparatedVariation.periodic` (`OA/CommonRing/SeparatedVariation.lean`, `871fd006d`, only 6 modules). It proves "closed" from the
  Ward identity, but its expansion on varied words is a field. `PeriodicRows.periodic_from_null` (same directory) also proves the zero mean value, from data on null labels.

#### Why it does not fit

- **FourModes.** `dirac_estimates` is about `bandDirac d.F` for any `Band U B`, with `U` in the ball of radius `n^-4` around the reference. `fineBand` and `centeredFine`
  build such a band from the **microscopic** overlap itself, so the operator is not the obstacle. The seam and the Wilson operator have the same formula as ours
  (compared by reading). The operators blocked to a terminal scale are in `native_witness` and `patch_result` (`OA/NativeGrid/`, `136cd7563`): `n = 32·3^i·3^l`, all depths, same ball,
  bounds uniform in the depth. But they take the stationary matrix as a hypothesis (`ConnectedRows`). All of this is near one reference, not the full integral.
- **PairSaturation.**
  - `magnetic_positive`: microscopic operator, the full integral, vacuum and pair positive, no analytic hypothesis. But the lower bound `finiteRatio` depends on the cutoff, holds
    for late cutoffs only, and goes to zero with the spacing.
  - `held_ratio` and `quotient_interval`: bounds that do not depend on the cutoff, from both sides. But the expansions of the integral are fields of the structures
    `Held` (`Marked`, `Unmarked`) and `JointTags`. No merged theorem constructs `Held` or `JointTags` for the interacting integral.
  - `ActualPair9CutoffSource.lower`: a lower bound chosen before cutoff and period, on abstract measure spaces. The pair density formula and its error, the terminal map and
    the lower bounds of the weights are fields.
  - `mass_gap_u15_localized_same_P_BPS_reference_20261229` has no Lean, and its review claims no interacting lower bound.
- **PeriodicFunctional.** `ordered_cutoff_period_selection` (same packet, `2b7858abb`) chooses a different cutoff sequence for each period. Our node needs one, so we used `bounded_complex_tests`
  twice. `actual_ordered_centered_quotient` (`NativeFunctionalAQuotient947.lean`, `3b47cb135`) and `PeriodicRows.descend` show that null labels of A vanish in P, but from assumed rows. No lattice object occurs.
- **AuxiliaryTransfer.** Upstream's whole chain is `physical_selected_gap` (`OA/PhysicalSelection/PhysicalSelectedGap.lean`, `ee745d4f0`, 999 modules): `0 < margin ≤ Re ξ` from the structures
  `MarkedHistory`, `RawPair` and `PhysicalPair`. They contain U15, U16 and the expansion as fields. Upstream compares P with A only from above (`periodic_floor`), which is weaker than our `ν(φφ) = ξ`.
- **PlusField.** `actualFaithfulScalar_point_label` (`mass_gap_u1_native_same_sector_scalar_20261229/NativeActualChiralScalarPoint947.lean`) assumes that the scalar is the given label (`hLabel`).
- **EuclideanSymmetry.** No theorem on restored rotations, the charge modulo four, or Ward identities for lattice limits. The `CommonRing` files take them as fields.
- **TwoPointIsXi.** `flux_square`: the point field applied twice to the vacuum gives `ξ Ω`, without uniqueness of the vacuum. That is the right content. But `ξ` is the number in an
  expansion on separated words (`RawPair`, a structure), not the number in our `RingAt`, and the fields come as heat families.

#### What is missing for U15

One estimate, MG Twisted pair (4): with `u₀` the subtracted energy, `c ≤ e^(-u₀) Z_P(f,g)` and `c ≤ e^(-u₀) Z_P ≤ C`, with `c, C > 0` that depend neither on the cutoff `N` nor on the period of A.
In upstream's terms: construct `Held` and `JointTags` for the interacting integral at every cutoff, with one choice of constants. That needs
- the density left after integrating out all steps, on the magnetic ball (pair) and on the flat ball (vacuum), as `exp` of a sum whose total is at least `-C(1+x)n^4` (`Marked.original`, `prices`, `exponent`);
- an absolute bound of the same density everywhere, for the upper bound (`JointTags.control`, `original`);
- the stationary matrix with its decay (`ConnectedRows`, U03).

Equivalent form in Lean: `separated_criterion` (`OA/MagneticSector/PairCriterion.lean`, `501d14c3a`): eventual upper and lower bounds of the normalized pair, and a lower bound of a variance.
Upstream's notes of 30 December say the same: the crude vacuum bound "does not establish Pair's fixed-period cutoff-independent positive margin"
(`mass_gap_complete_history_moving_observer_magnetic_chart_sources_20261230/`, note on the massless flat ball).

#### `FourModes`

With `4 ∣ n` the node should follow from the three theorems in the table, with `c = ε/192` and small glue lemmas. This is a reading, not
compiled. For `n ≡ 2 mod 4` nothing merged decides it, so the node asks `4 ∣ n`.

#### Read and not read

- Statements read: the theorems named above and their structures; the U15, U16 and U17 packets of 29 December; the main `CommonRing` and `PhysicalSelection` files.
- Notes: Nonvanishing in full; Twisted band, Twisted pair, Periodic functional and the Gap application in part.
- README only: both U14 packets, `mass_gap_periodic_sign_and_pressure_20261229/18`, `mass_gap_u13_actual_P_winding_and_mixed_hit_20261229`. Of the 30 December packets three U15 notes were read in part.
- Not read: upstream's proofs, `MagneticScatter`, the U03 and U13 packets that mention U15. "Nothing found" rests on `git grep` over names and statements of all Lean files.

U18 is the merged `GoT.gapOfTheory`: `final_of_nodes` applies it.

## 3. Where U07, U08 and U09 enter

They stay in the DAG as a gate of upstream's route to U18. This section only records what the alternate route `final_of_nodes` uses.

These steps give uniform control of the small eigenvalues of the overlap operator, for the convergence of the
gluino two-point family with its low spectrum (D01.2).

**Short answer.** At m = 0 no use was found in the proofs of U05, U11, U12, U16, U17, nor in Lean. For m > 0 the
sharp comparison (U09) is not used either, but simple bounds on inverse rows, which are also inputs of U08, are used in U04/U05.
Upstream's own rubric does make U18 depend on U09.

### Per node

`OA` = `overlap_adjoint_20261205`, `MG` = `mass_gap_20261227`, `VSM` = `mass_gap_d01_vanishing_sea_mass_20261229`,
`CRT` = `mass_gap_d01_common_residual_trajectory_20261229`.

| Node | Verdict | Evidence |
|---|---|---|
| U11 charges | **not used** | `OA/overlap_schedule_symmetry_dec26.md` Lemmas 1–3, Theorems 1–3 ((13)–(16)); `OA/overlap_schedule_operators_dec26.md` (16)–(24); `OA/overlap_supercharge_algebra_dec25.md` Theorems 1–4, (27). The vacuum energy note (`OA/overlap_vacuum_energy_zero_dec26.md`) was only searched, not read as a proof |
| U12 currents, anomaly, Ward defects, m = 0 | **not used** | `OA/overlap_schedule_breaking_dec26.md` l. 40–435 (m = 0 at l. 47; l. 464 excludes m > 0); `OA/overlap_supercurrent_separated_dec25.md` Lemma 3 (9b)–(11), Theorems 3, 4 ((12)–(18)); `OA/overlap_complete_breaking_dec26.md` (5), (8)–(18); `OA/ward20_current_and_defect.md:218` "There is no pointwise physical inverse in (7)–(10)" |
| U12, m > 0 | **sharp comparison not used** | The mass term in the divergence vanishes as `P_N |m| √M ≤ P_N ρ/√M`, `CRT/mixing.md:163` (3), by power counting. `CRT/limits.md:240-250` asks only for Mixing (1)–(7) and Incidences (1)–(3) |
| U16 periodic / antiperiodic | **not used** | `MG/gap_periodic_functional_dec27.md` (3)–(8), l. 1–475; massless, l. 8–11 |
| U17 nonvanishing | **not used** | `MG/gap_nonvanishing_dec27.md` (1)–(11); `MG/gap_twisted_pair_dec27.md` (3), (9), (10); `MG/gap_twisted_band_dec27.md` (3)–(9). The last one does use small singular values, but of one explicit magnetic background, and proves them there |
| U04/U05, m = 0 | **not used** | All correlation functions converge together by compactness: `OA/overlap_schedule_limits_dec26.md:60-66` "The mass is zero at each depth and there is no separate mass limit". This note was searched and read in part |
| U04/U05, m > 0 | **sharp comparison not used; simple inverse-row bounds used** | Below |

**Why no inverse appears at m = 0.** The notes delete pairs of fields before they divide by the Pfaffian:
`OA/overlap_composite_contacts_dec25.md:202-250` (5), "without any pointwise inverse or any division by P(∅)";
`OA/overlap_occupied_words_dec24.md:141-195` (4)–(6); `OA/overlap_division_square_dec24.md` (1), l. 57 "No inverse appears".

**m > 0 in detail.**
- The limit m → 0 of the measures: `VSM/selection.md:68-157` (1) uses Analytic (5) and Paths §3, not Sharp.
- Used there: `VSM/source.md` (3) `‖K_m‖ ≤ 1/m`, (4)–(6); `VSM/paths.md:143-185`; `CRT/continuations.md` (2), (3)
  (l. 131–142, 200–231). They follow from the gap m of the massive operator and positivity, not from control of its
  small eigenvalues.
- Not used there: `VSM/sharp.md` (2), (5) and the refined bound `VSM/columns.md:18-26` (1).
- The selection does ask for Sharp (2), (5) on the same subsequence (`VSM/selection.md:170-181`), but only so that D01.2 holds too.
  `CRT/products.md:11-13` cites it for "the spectral conclusion".
- With m = 0 at every lattice, as our `Trajectory` allows, these row bounds are not needed.

### Lean

- `gap_of_ward_circles`, `mass_gap_h1_native_point_transfer_20261228/WardCircles.lean:24-40` (`6cd7efdb9`), and `gap_of_ward_laboratory`,
  `WardLaboratory.lean:29-47` (`494d57984`): the hypotheses concern continuum fields only.
- U18, `mass_gap_u18_actual_selected_E4_application_dec29/ActualCommonRNU18Terminal.lean` (`317d2023d`): its estimate
  `OriginalE4OddShellBound851` concerns energy shells of the physical Hilbert space, not eigenvalues of the overlap operator.
- The import closures (1213 and 1326 modules) contain no module of a D01, U07 or U08 packet, and not the lattice module
  `ActualFiniteSU2OverlapU01`.

### Who does depend on them

- The rubric, `mass_gap_h1_u1_progress_20261228/rubric.json`: U08 ← U07; U09 ← U07, U08; **U18 ← U09**; U19 ← all.
- D01.2 itself, that is the stronger claim about the low spectrum of the two-point family.
- `mass_gap_u12_native_measured_ward_20261229` is labelled U07–U09 and U12. Its Ward identity has no such input; its
  window part takes the Sharp estimates as input.

### Two cautions for a quotation

- "No note cites D01.2" would be wrong. Notes labelled D01.2 are cited downstream, for example
  `OA/overlap_running_witness_dec25.md:4` in `OA/overlap_supercharge_algebra_dec25.md:19`, Theorem 3. Their content there is
  the running of the coupling, not the low spectrum.
- "Not used" means: the proofs named above were read, and the notes they cite were searched one level down (111 notes) for
  small eigenvalues, inverse rows, spectral windows, chirality pairs, residual mass, the two-point family and D01. The
  notes behind those, and the November manuscript, were not checked.
