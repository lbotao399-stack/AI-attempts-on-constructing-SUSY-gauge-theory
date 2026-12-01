# 12. What this project has already reproduced from the October construction

Issue #85 (october-recovery), area 12. Read-only digest.

## 0. Sources, pins, tags

- Project material: branch `origin/work/27-october-ym-majorana`, head `44cb51e63b4aa93699708c6d999fc589025ec88a` (2026-11-24 19:44 -0800), directory `n1/research/october_ym_majorana_20261124/` (739 tracked files). Prefix `P/`.
- October package: commit `b379615f559643d30b49fb2e05e1efb83d755fc8` (`P/october/integrity.json`, field `commit`). Prefix `S/` = `submissions/openai-20261028/submission/`, prefix `K/` = `submissions/openai-20261028/`.
- Local replay area: `W/` = the working directory of the PR #53 replay on the operator's machine (path omitted).
- Tags. FORMAL: transcribed from a Lean statement (file and line given; October source or project Lean). DERIVED: reading of definitions, proofs, receipts, logs or project notes (files named). ASSESSMENT: assessment text, section given.
- Project `.md` files are analytic notes, not Lean. They are labelled NOTE. Their correctness is not evaluated; only the existence of the files they cite was checked (Section 6).
- Line numbers of project files refer to the blob at the branch head.

## 1. October statements re-read or re-checked by the project

### 1.1 Statements located in the October source (pointers verified in this digest)

1. Public endpoint. FORMAL `S/ChallengeSpec.lean:186-188` `YangMills.JointExistence`:
   $\forall g$ simple, $\exists C$ : `WilsonFamily g`, `WilsonRegularity C` $\wedge\ \forall p:\mathbb N\to\mathbb N$ strictly monotone, $\exists q$ strictly monotone, $\exists T$ : `Hierarchy C`, `T.Properties (p ∘ q)`.
   `Properties` (`S/ChallengeSpec.lean:177-181`) has fields `wilson`, `reconstruction`, `ope`, `nonfree`. SU(2) instance: FORMAL `S/ConcreteSU2.lean:15-18` `YangMills.su2Theory`. Project reading: `P/october/reconstruction.md:3`.
2. Detailed endpoint. FORMAL `S/Construction.lean:15-31` `YangMills.constructed`: $\forall g$ simple, $\forall b>0$, $\exists C$ : `YM.Family g.core` with `C.path.levels.clock.kernel.penalty = b`, `C.Makes`, `WilsonRegularity (wilsonFamily C)`, and $\forall p$ : `Extraction.Order` $\exists\,q,S,F,L,Q,M,X$ with `(hierarchy F Q).Properties (p.refine q).per`, `(hierarchy F Q).Contacts`, and the listed headline clauses. Project reading: `P/october/reconstruction.md:3`, `:16` (A7).
3. Running clause of the public family. FORMAL `S/ChallengeSpec.lean:12-14` `WilsonRegularity.running`: $\exists\,\mathrm{slope}>0$, $\forall\varepsilon>0$, $\forall^\infty N$, $\forall p$: $\lvert \beta_{N,p}/\log(1/a_N)-\mathrm{slope}\rvert<\varepsilon$.
4. Finite law (project label A3). FORMAL `S/PublicWilson.lean:25-33`: `wilsonEnergy U` $=\sum_{(x,\{i,j\})}\bigl(1-\operatorname{Re}\operatorname{tr}U_{x,ij}/(n+1)\bigr)$; `wilsonLaw g l β haar` $=$ product Haar with density $e^{-\beta E(U)}/\int e^{-\beta E}$. Finite moments, smear and limit order: `S/PublicWilson.lean:54-57` (`finiteMoment`), `:79-81` (`smear`), `:85-90` (`Converges`). Project reading: `P/october/reconstruction.md:5-14`.
5. Scale history. FORMAL `S/YM/RG/History.lean`:

```lean
def Transfer (N p m : ℕ) :=
  let C := A.levels.clock
  (A.rep N p m).eval = (C.op m p).push (A.β N p (m+1)) (A.rep N p (m+1)).eval ∧
  |A.β N p (m+1) - A.β N p m - G.slopeConstant*Real.log (A.S.block m).val| ≤
    (C.params (m+1)).drift
def Running := ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ N p,
    m ≤ N → |A.β N p m - A.levels.clock.hatBeta m| ≤ ε * A.S.scale m
structure Selected : Prop where
  path_shared (N p q m : ℕ) : m ≤ N → (A.rep N p m).path = (A.rep N q m).path
  represents (N p m : ℕ) : m ≤ N → A.Conv N p m
  starts (N p : ℕ) : (A.rep N p N).v = 0 ∧ (A.rep N p N).eval = bare (A.β N p N)
  steps (N p m : ℕ) : m < N → A.Transfer N p m
  reaches (N p : ℕ) : A.β N p 0 = A.levels.clock.bar
  running : A.Running
```

   (lines 223-240). Also `Calendar.hatBeta m = bar + G.slopeConstant * scale m` (`:79`), `History.partition_eq` (`:242-249`), `Schedule.scale m = log(1/a_m)` (`S/YM/Lattice/Scale.lean:115`), `bare β U = exp(-β * energy U)` (`S/YM/Wilson/Law.lean:58`). `S/YM/Gauge/Colors.lean:180-184`: `casimir` $=-\sum_i\operatorname{tr}(\operatorname{ad}_{b_i}^2)/\dim$, `slopeConstant` $=11\,C_A/(24\pi^2)$. Project reading: `P/october/reconstruction.md:14`, `P/october/selected_history_comparison.md:3`.
6. Gauge step. FORMAL `S/YM/RG/Block.lean:77-79` `StepData.push β F V` $=\int \mathrm{density}_\beta(U,V)\,F(U)\,d\mathrm{prior}_f(U)$; `:158-163` `StepData.IsKernel` with fields `positive` ($0\le$ density), `meas`, `bound`, `integrable`, `total` ($\int \mathrm{density}_\beta(U,V)\,d\mathrm{prior}_c(V)=1$). `S/YM/RG/Push.lean:33-43` `push_integrable`, `push_integral` ($\int \mathrm{push}\,F=\int F$). `S/YM/RG/History.lean:158` `transition_mass : (s.clock.op m p).IsKernel β G`.
7. Curvature-kernel lemma used by the project. FORMAL `S/YM/WilsonBulk/Vacuum/Quadratic.lean:24-25,44-51`:

```lean
def actionKernel (P : Row Two Two) : Row PotentialForm PotentialForm :=
  composeRows (composeRows (transRows (cobound 1)) P) (cobound 1)
lemma normalized (hs : 0< σ) (h : P.strip σ A) (hk : Q.strip σ B) (hz : P.read 0=Q.read 0)
    (i j) : Blind 3 (minusRows (actionKernel P) (actionKernel Q) i j) := by
```

   with `Blind k f := ∀ p, DegLess k p → HasSum (fun x => f x * p x) 0` (`S/YM/WilsonBulk/Grid/Blind.lean:116`) and `DegLess k F := ∀ l : List Axis, l.length = k → Newt.iterate F l = 0` (`:30`). In notation: for plaquette rows $P,Q$ with $e^{\sigma\lvert z\rvert}$-weighted summability, $\sigma>0$, and equal zero-frequency matrices, $\sum_{z}[d^{T}(P-Q)d]_{ij}(z)\,p(z)=0$ for every $p$ whose third iterated differences vanish. Project reading: `P/october/wilson_majorana_three_moments.md:7-13`.
   DERIVED (this digest, `S/verification/declaration-usage.tsv`, row `YM.WilsonBulk.Vacuum.Quadratic / YM.WilsonBulk.normalized`, source line 44): status `outside`, i.e. not reached by any headline proof term (meaning of the column: `S/README.md:54`). `YM.WilsonBulk.Blind` (line 116) is also `outside`.
8. Scope of the induction (pointers used by the project in `P/wilson/saturated_rough_field.md:28`). FORMAL `S/YM/Shoot/Criteria.lean:88-96`: `Relays.link : u.eval = (a.clock.op m p).push v.beta v.eval`, `Relays.drift : |v.beta-u.beta-G.slopeConstant*Real.log (a.S.block m).val| ≤ (a.params (m+1)).drift`, `Starter.raw : u.eval = bare u.beta`. FORMAL `S/YM/RG/Activities.lean:62-66`: `Activities` has `E K : ℕ → Config G n → ℝ`. FORMAL `S/YM/RG/History.lean:179`: `Rep.eval U = Real.exp (R.exponent U) * R.activities.gas R.p U`. FORMAL `S/YM/Primitives/SMALL_FIELD_EXTERIOR/Wall.lean:53-57`: `Barrier.energy`.
9. OPE target of the review group. FORMAL `K/checks/OPESpec.lean:31-45` `YMReview.OPE.CommonOPE`: `coefficient_radius` ($\lVert c\rVert\le r^{\,j-\sum_k d_k-\varepsilon}$ for $0<r<\rho$, $\rho$ chosen before $x,o$) and `remainder_radius` ($\lVert \mathrm{grouped}-\mathrm{truncated}_D\rVert\le r^{\,D+1-\sum_k d_k-\varepsilon}$, $\rho$ chosen before the phase $s$ and positions). Project reading: `P/october/reconstruction.md:38`.

### 1.2 Cross-reference with the assessment

- ASSESSMENT §4.3, Theorem 4.1, eq. (7): $\limsup_{N}\sup_p\lvert\beta_{N,p}/\log(a_N^{-1})-11C_{\mathfrak g}/(24\pi^2)\rvert=0$. Project values: `P/october/SU2Dimension.lean:160,173`.
- ASSESSMENT §7.2, Theorem 7.1, eq. (16): $\lim_{r\downarrow0}r^8\log^2(1/r)\,S^{\xi_*}_{\Theta\Theta}(-re_0/2,re_0/2)=3\dim_{\mathbb R}\mathfrak g/\pi^4$. Project value $9/\pi^4$: `P/october/reconstruction.md:30-34`.
- ASSESSMENT §12.2, table rows A1-A8: the labels A1-A8 used in `P/october/reconstruction.md` are the review group's eight checks (A1 scalar OS axioms, A2 field content, A3 finite lattice law, A4 leading trace law, A5 common scale and probe, A6 translation Ward identity, A7 combined acceptance, A8 OPE statement).
- ASSESSMENT §7.4: the submission proves free-Maxwell agreement of stress-tensor correlations along one sequence $r_k\downarrow0$ (mixed theory).

### 1.3 Project Lean corollaries on October objects (pure theory)

All in `P/october/`. "Compiled" = `.olean` with identical source hash present in `W/october-geometry/` and an axiom log listing only `propext, Classical.choice, Quot.sound` (Section 2.5).

| Module | Declarations (FORMAL, lines) | Content | Local status |
|---|---|---|---|
| `SU2Dimension.lean` | `su2_lie_dimension` (76), `su2_trace_color_factor` (113), `su2_trace_limit_of_color` (119), `su2_casimir` (160), `su2_slope_constant` (173) | `SUtwo.lieDim = 3`; $3\cdot3/\pi^4=9/\pi^4$; `SUtwo.casimir = 8`; `SUtwo.slopeConstant = 11/(3π²)` | compiled |
| `PureRunning.lean` | `su2_selected_running` (13), `su2_selected_excess` (35), `su2_final_running` (46) | Section 3, L7; Section 4, N1 | compiled |
| `PhysicalScale.lean` | `log_lattice_side` (11), `su2_running_by_side` (22), `su2_fixed_volume_running_by_side` (43) | Section 3, L7 | compiled |
| `SignedKernel.lean` | `push_signed_distance` (18), `history_signed_distance` (44) | Section 3, L6 | compiled |
| `HeavySeaRows.lean` | `probability_weight_error` (13), `reweighted_rows` (49) | Section 3, L1 | compiled |
| `WilsonSmearComparison.lean` | `smear_volume` (14), `smear_error` (31), `smear_tendsto_of_moment_error` (54) | Section 3, L1 | compiled |
| `RegisteredCylinder.lean` | `registered_cylinder_bound` (14), `registered_cylinder_mesh` (51) | Section 3, L13 | compiled |
| `TraceSpectrum.lean` | `su2_trace_spectrum` (15), `su2_trace_excludes_wick` (28) | cone density $\tfrac{3}{512\pi^5}\,m(p)^2$ on the forward cone, exclusion of each `Wick.Collection`; hypotheses `TraceSpectrum F μ`, `EuclideanAsymptotic F (3·lieDim/π⁴)` | compiled |
| `TranslationShells.lean` | `translation_shell_germ` (16), `translation_shell_derivative` (28), `translation_shell_commutes` (45), `nested_translation_shells` (64), `nested_translation_windows` (108) | two nested stress-shell integrals act as commuting central-coordinate derivatives in every phase | compiled |
| `EuclideanShellAlgebra.lean` | `rotation_translation_bracket` (16), `angular_shell_on_translation` (47) | $\mathrm{lie}(g)\partial_aB-\partial_a\mathrm{lie}(g)B=\sum_k g_{ka}\partial_kB$ | compiled |
| `NestedEuclideanShells.lean` | `outer_rotation_inner_translation` (37), `outer_translation_inner_rotation` (66), `mixed_stress_shell_commutator` (130), `nested_rotation_shells` (148), `rotation_stress_shell_commutator` (178) | Euclidean brackets on separated phase correlations | compiled |
| `OPEClusterIntegral.lean` | `cluster_radial_remainder` (33) | with $p=4n+D+1-\sum_i d_i-\varepsilon>0$: $\int_0^R r^{4n-1}\lVert\mathrm{remainder}(r)\rVert\,dr\le R^p/p$ for $R\le\rho$, $\rho$ before phase, positions, shape; hypothesis `CommonOPE T` | compiled |
| `CommonWitness.lean` | `accepted_with_common_ope` (15), `su2_wilson_contacts_and_ope` (33) | one family, one final witness, `Properties`, `Contacts`, `CommonOPE`; imports `CombinedAcceptance`, `OPECheck`, `ConcreteSU2` | not compiled (no `.olean`; source-checked only, `P/october/su2_dimension_and_trace.md:30`) |
| `SU2TraceWitness.lean` | `accepted_su2_trace_nine` (12), `su2_common_ope_and_trace_nine` (21) | $K_2(x)\lVert x\rVert^8\,\mathrm{uvLog}(x)^2\to9/\pi^4$ on the accepted witness; imports `CommonWitness` | not compiled |

Analytic (NOTE) results about the pure October theory only:
- `P/october/trace_spectrum_and_wick.md:5-28`: $\lim_{R}\frac{\log^2R}{R^8}\mu\{p^0\le R\}=\frac1{4480\pi^4}$ for the spectral measure of the centered trace.
- `P/october/trace_invariant_mass_and_subtractions.md:3-13`: $\lim_M M^{-6}\log^2M\,\rho([0,M^2])=1/(512\pi^5)$; twice-subtracted $\Pi$ with $\lim_s s^{-2}\log s\,\Pi(s)=3/(16\pi^2)$. Review: `..._review.md`.
- `P/october/reconstruction.md:52-72` (stress shells), `:74-81` (OPE cluster).

## 2. Local Lean replay: compiled and pending

### 2.1 Official all-stage replay (still running at the time of reading)

DERIVED from `K/runs/local-bounded-31714/result.json`, `K/runs/local-bounded-31714/submission-build.log`, `W/lean-tools/replay.py`, process table.
- Command: `scripts/verify.py all` with `lake build WilsonReference WilsonConstruction`, Lean 4.32.0, `LEAN_NUM_THREADS=3`; started 2026-11-24T15:23:38Z; `result.json` field `status` = `running`; step `dependency-cache` exit 0 (524 s); step `submission-build` has no `exit_code`.
- Log snapshot: mtime 2026-11-24 20:29:03 -0800, 17,497 lines, last line `[15905/15985] Built YM.RG08.Flat.Entrance (56s)`. A `lake build` process (pid 39503) and three `lean` workers on `YM/UVExtension/{Gale/Mare,Pier/Vast,Gale/Swap}.lean` were alive at 2026-11-25T04:30Z.
- Counts in the snapshot: 7,253 distinct `Built` modules = 7,241 `YM.*` + 10 top-level (`Challenge`, `ChallengeSpec`, `ContactBridge`, `ContactSpec`, `HierarchyBridge`, `PublicTheory`, `PublicView`, `PublicWilson`, `TraceBridge`, `WilsonBridge`) + 2 Mathlib; 780 of them flagged with warnings; 0 lines containing `error:`.
- On disk: 9,457 `.lean` files under `S/YM/`, 16 top-level `.lean` files.
- Not yet in the log (on-disk minus built; membership in the import closure of the two targets not determined): 2,216 `YM.*` modules. By second path component: `RG08` 705, `FullVolume` 574, `RemainderComparison` 322, `WilsonBulk` 161, `RG12` 75, `RG05Readout` 70, `Extension` 57, `UVExtension` 50, `OPE` 46, `PertExtension` 33, `Integration` 31, `SharpGram` 27, `R2I` 20, `Trace` 16, `RG17` 11, `UVExt` 6, `Contact` 3, `Frontier6` 3, `Nonperturbative` 2 (`Continuum`, `Headlines`), `Examples` 1 (`SU2`), `Independent` 1 (`ConstructionRun`), `Pert` 1, `Trace2` 1. Top-level not yet built: `Construction`, `Solution`, `ConcreteSU2` (also `Verify`, `VerifyJoint`, `YM`).
- Built in the snapshot and used by the project: `YM.RG.{Block,Push,History,Activities}`, `YM.Gauge.Colors`, `YM.Spec.Closed`, `YM.Wilson.Law`, `YM.Extraction.LatticeFamily`, `YM.Source.{Local,Insertion,Construction}`, `YM.Labels.Reference`, `YM.Work.{A10,A13,D01}`, `YM.Push.STRESS_FLUX.Annular`, `YM.Extra.MULTISOURCE_TRAJECTORIES.BirthBounds`, `YM.TraceExtension.{WilsonTrace,LogScaling,Wick.Refute}`, `YM.Next.FOUNDATIONS.SU2`, `YM.Shoot.Criteria`, `YM.Primitives.SMALL_FIELD_EXTERIOR.Wall`.
- Not built in the snapshot and cited by the project: `YM.WilsonBulk.Vacuum.Quadratic`, `YM.WilsonBulk.Grid.Blind` (source of Section 1.1 item 7), `YM.RemainderComparison.Relative`, `YM.Examples.SU2`, `YM.Nonperturbative.Continuum`.

### 2.2 Integrity, tools, controls

DERIVED from `P/october/integrity.json`, `P/october/controls.json`, `K/runs/20261124T151409.307250Z/result.json`, `K/runs/local-tools-{10428,10748}/result.json`, `K/runs/local-controls-10748/`.
- Integrity stage `passed`: 9,508 submission files, 43 review modules, manifest sha256 `7b4aefb2…4d9329`; four OS declarations (`OSInnerProduct`, `OsterwalderSchraderAxioms`, `OSArityLinearGrowthCondition`, `BorchersSequence`) match upstream text after normalization; stated limitation: upstream projects not jointly compiled.
- Tools stage: first attempt `local-tools-10428` `failed` (clone exit 128); second `local-tools-10748` `passed` (comparator `d03acab1…`, lean4export `4e791520…`).
- Controls stage `passed`: `control-accept` exit 0; `control-statement_mismatch`, `control-forbidden_axiom`, `control-definition_mismatch` exit 1 as expected. The control logs act on a smoke theorem `comparatorSmoke`. Stated scope (`controls.json`, field `scope`): the three substantive endpoints are checked by the all-stage run, which has not finished (2.1). Comparator mode: no Landrun isolation or external kernel.

### 2.3 Review modules `K/checks/` (43 registered)

DERIVED from `P/october/review_progress.json` (`completed: 35`, `registered: 43`), `W/october-geometry/ready-review/{result.json,pending.json}`, `W/october-geometry/trace-os/successful.json`.
- Compiled, exit 0 (35): `YangMills.OSRecon.Vendored.{Spacetime,TensorProduct,ZeroDiagonal,OSConj,Axioms}`, `YangMills.OSRecon.Growth`, `ImportedCenterWeights`, `ImportedDiagonalFlatBounds`, `ImportedSchwartzDomain`, `ImportedSchwartzProduct`, `ImportedSchwartzCutoffs`, `ImportedReflectionApproximation`, `ImportedAFGauge`, `ImportedAFSpecification`, `ImportedLGTData`, `LGTWilsonBridge`, `CommonScaleAudit`, `WardFormulationAudit`, `OPESpec`, `ClusterCore`, `ClusterCones`, `CompletenessAudit`, `SourceScalar`, `ClusterKernel`, `Coordinates`, `TargetKernel`, `ClusterTarget`, `Temperedness`, `ClusterDomination`, `ClusterSchwartz`, `Invariance`, `ReflectionTransport`, `ReflectionPositivity`, `ArityGrowth`, `AFSourceBridge`. Every printed axiom report is `[propext, Classical.choice, Quot.sound]`.
- Pending (8): `RemainingObligations`, `CompleteOS`, `NonzeroPhysicalObservable`, `TwoPointPhysicalObservable`, `AcceptanceSpec`, `CombinedAcceptance`, `AxiomAudit`, `OPECheck`. Blocking imports recorded in `pending.json`: `YM.Nonperturbative.Continuum`, `Construction`, `Solution`.
- By assessment label: A2 (`CompletenessAudit`), A3 (`LGTWilsonBridge`), A4 (`AFSourceBridge`), A6 (`WardFormulationAudit`), A8 specification (`OPESpec`) compiled; A1 partially (`ArityGrowth`, `ReflectionPositivity`, `ClusterSchwartz` compiled, `CompleteOS` pending); A5 partially (`CommonScaleAudit` compiled, `TwoPointPhysicalObservable` pending); A7 pending; A8 check (`OPECheck`) pending.
- `P/README.md:109` states "nineteen independent review-module compilations"; the receipt at the same commit records 35.

### 2.4 Worked examples `K/docs/examples/` (7 registered)

DERIVED from `P/october/examples_progress.json` (`completed: 2`, `registered: 7`, 11 printed declarations).
- Compiled: `OperatorContent-20261028.lean` (7 declarations), `TranslationWard-20261028.lean` (4 declarations).
- Not compiled: `OSAxioms-20261028.lean`, `LatticeAndScale-20261028.lean`, `LeadingTrace-20261028.lean`, `CommonOPE-20261028.lean`, `OctoberChain.lean`.

### 2.5 Project modules `P/october/*.lean` (14)

DERIVED from `W/october-geometry/` (sha256 of each local `.lean` equals the branch blob; logs `casimir-build.log`, `running-build.log`, `side-build.log`, `kernel-build.log`, `published-foundations.log`, `spectral-specialization.log`, `translation-shells.log`, `EuclideanShellAlgebra.log`, `NestedEuclideanShells.log`, `OPEClusterIntegral.log`) and receipts `P/october/{trace_spectral,translation_shells,euclidean_shell_algebra,nested_euclidean_shells,ope_cluster_integral}_replay.json`.
- Compiled (12): `SU2Dimension`, `PureRunning`, `PhysicalScale`, `SignedKernel`, `HeavySeaRows`, `WilsonSmearComparison`, `RegisteredCylinder`, `TraceSpectrum`, `TranslationShells`, `EuclideanShellAlgebra`, `NestedEuclideanShells`, `OPEClusterIntegral`. For `HeavySeaRows`, `WilsonSmearComparison`, `RegisteredCylinder` an `.olean` is present and no log file is stored; `P/october/heavy_gluino_recovery_review.md:21` reports the axiom list for `HeavySeaRows`.
- Pending (2): `CommonWitness`, `SU2TraceWitness` (depend on pending review modules `CombinedAcceptance`, `OPECheck`).
- Submission modules compiled separately from the lake build for these corollaries: 17 `YM.TraceExtension.*` modules (`trace_spectral_replay.json`, field `input_sha256`); `YM.Trace.{BoundaryUnique,AnalyticIntegral,Schwartz,Weight,Diagonal,Fields,ConeValues,Ordered,Center}`, `YM.TraceExtension.{Sundial.Hours,Agora,Link.Rad,Link.Esc,Endpoint}` (`W/october-geometry/trace-os/successful.json`).

### 2.6 Python replays

DERIVED from `P/README.md:127-147` and `W/stiffness-replay.log`: the finite replays `october/verify_majorana_flat_response.py`, `october/check_october_moments_independent.py` and the other `verify_*.py` are reported with exit 0. They test finite identities of the Wilson-Majorana notes, not October Lean statements.

## 3. Results linking the October pure-gauge family to the Wilson-Majorana measure

Notation: $s$ lattice side in sites, $V=s^4$, $E(U)=\sum_P(1-\tfrac12\operatorname{tr}_{\mathbf 2}U_P)$, $\mu_\beta$ the October law of Section 1.1 item 4 for SU(2), $P_m(U)$ the oriented vacuum Pfaffian of the adjoint Wilson-Majorana operator with antiperiodic time seam, $q=4/(4+m)$, $h=1/(4+m)$, $P_{m,2k}$ the tensor of complementary Pfaffians with $2k$ insertions. "October schedule" means the bare $\beta_{N,p}$ of a submitted family, for which $\beta/\log s\to11/(3\pi^2)$ at fixed physical period (L7).

**L1. Row comparison for a reweighted October family.** FORMAL, project Lean, compiled. `P/october/HeavySeaRows.lean:49-62`:

```lean
theorem reweighted_rows
    (w : (N p : ℕ) → YangMills.Configuration g (C.period p * C.denominator N) → ℝ)
    (o : ℕ → ℕ)
    (corr : {n : ℕ} → (Fin n → C.Token) → YangMills.Points n → ℂ)
    (hc : C.Converges o corr)
    (hw : ∀ (n : ℕ) (v : Fin n → C.Token)
      (t : YangMills.WilsonFamily.SeparatedTest n) (p : ℕ), C.suitable p t →
        Tendsto (fun N => reweightedSmear C w N p v t - C.smear N p v t)
          atTop (𝓝 0)) :
    ∀ (n : ℕ) (v : Fin n → C.Token) (t : YangMills.WilsonFamily.SeparatedTest n),
      (∀ᶠ k : ℕ in atTop, C.suitable (o k) t) ∧ ∃ row : ℕ → ℂ,
        (∀ p, C.suitable p t →
          Tendsto (fun N => reweightedSmear C w N p v t) atTop (𝓝 (row p))) ∧
        Tendsto (fun k => row (o k)) atTop (𝓝 (∫ x, t x * corr v x))
```

- `reweightedMoment` (`:32-37`) $=\int w_{N,p}(U)\prod_i\mathrm{insertion}_{N,p}(v_i,x_i,U)\,d\mu_{\beta_{N,p}}(U)$; `reweightedSmear` (`:39-44`) is the October `smear` with this moment. The weight $w$ is an arbitrary real function; the hypothesis `hw` is not discharged in Lean.
- `probability_weight_error` (`:13-17`): $\mu$ probability, $\lvert w-1\rvert\le\varepsilon$, $\lVert f\rVert\le M$, $f$ and $wf$ integrable $\Rightarrow\lVert\int wf\,d\mu-\int f\,d\mu\rVert\le\varepsilon M$.
- `P/october/WilsonSmearComparison.lean:31-38` `smear_error`: $\sup\lVert t\rVert\le B$ and $\forall x\ \lVert\mathrm{reweightedMoment}-\mathrm{finiteMoment}\rVert\le\varepsilon\Rightarrow\lVert\mathrm{reweightedSmear}-\mathrm{smear}\rVert\le\mathrm{period}(p)^{4n}B\varepsilon$; `:54-62` `smear_tendsto_of_moment_error`.
- Mass regime: none in Lean. Coupling schedule: October $\beta_{N,p}$ unchanged.

**L2. Heavy-gluino recovery of the bosonic rows.** NOTE `P/october/heavy_gluino_recovery.md:3-25`; review `P/october/heavy_gluino_recovery_review.md`.
- Hypotheses: a submitted pure SU(2) family $C$; periods, spacings, couplings, insertions, extraction unchanged; weight $w=P_{m_N}/\mathbb E_\mu P_{m_N}$, $m_N>0$.
- Pointwise bound (`:5-10`), $s\ge4$, every $U$: $\lvert\log P_m(U)-6s^4\log(4+m)\rvert\le\delta:=3s^4q^4/(2(1-q))$; hence $w\in[e^{-2\delta},e^{2\delta}]$ and $\lvert\mathbb E_\mu(wX)-\mathbb E_\mu X\rvert\le(e^{2\delta}-1)\lVert X\rVert_\infty$.
- Mass schedule (`:17-20`), chosen before the volume subsequence: $q_N=2^{-N-3}/(s_NB_N^N)$, $m_N=4(q_N^{-1}-1)$, with $s_N=\max_{p\le N}$ side and $B_N=\max(1,\sup$ norms of the individual insertions of degree $\le N$, $p\le N)$. Alternative explicit schedule (`P/wilson/signed_window/october_grid_registered_fields.md:18`): $4/(4+m)=\exp[-(1+\log(1/a))^2]$.
- Conclusion: for $n$ insertions with fixed labels, moment error $\le C2^{-4N}\prod\lVert\cdot\rVert_{\ell^1}$ once $N\ge n$, degrees and $p\le N$; the reweighted smears have the same full ultraviolet limit at each suitable fixed physical volume and the same extracted hierarchy (via L1). Fixed nonzero gluino source degrees with polynomially bounded rows vanish after replacing $q_N$ by $q_Ns_N^{-N}$.
- Mass regime: $m_N\to\infty$. Coupling schedule: October schedule unchanged.

**L3. Pointwise determinant comparison and heavy-mass crossover.** NOTE `P/october/compact_stiffness_comparison.md`; review `..._review.md`.
- (a) (`:3-15`) $s\ge16$, $m>0$, $k=\lfloor s/4\rfloor$, $A(m)=24\pi^2\sum_{n\ge4}q^nn(n+1)(2n+3)^4$, $R(s,m)=12s^4q^k/(k(1-q))$. For every $U$: $e^{-R}e^{-(\beta+A)E(U)}\le e^{-\beta E(U)}P_m(U)/P_m(I)\le e^{R}e^{-(\beta-A)E(U)}$. $A(m)\le Cm^{-7}$ for $0<m\le1$ (`:27`).
- (b) (`:29-35`) for any fixed sequence of the submitted nonnegative gauge kernels and any nonnegative gauge test $F$: $e^{-2R}Z_{\beta+A}(F)/Z_{\beta-A}(1)\le\langle F\rangle_m\le e^{2R}Z_{\beta-A}(F)/Z_{\beta+A}(1)$.
- (c) (`:37-48`) $s,m\to\infty$: $\log[P_m(U)/P_m(I)]=-2h^4\sum_P\lvert v_P\rvert^2+\epsilon(U)$, $\lvert\epsilon\rvert\le2s^4q^6/(1-q)$; $\lim(\max_U-\min_U)\log P_m/(s^4h^4)=12$.
- (d) (`:50-62`) on the submitted refinement at fixed physical period, $m\to\infty$, $s^4h^4/\beta\to t<\infty$: $\log[P_m/P_m(I)]\to-18t$ in $L^1(\mu_\beta)$, $\mathbb E_{\mu_\beta}[P_m/P_m(I)]\to e^{-18t}$, normalized density $\to1$ in every $L^p$, $1\le p<\infty$; total-variation convergence of the whole gauge history.
- Mass regime: (a),(b) fixed $m>0$; (c),(d) $m\to\infty$. Coupling schedule: (a)-(c) any $\beta$; (d) October schedule.

**L4. Matched bare stiffness.** NOTE `P/october/heavy_stiffness_match.md:3-12`; review `..._review.md`.
- Hypotheses: fixed physical period of the submitted SU(2) family; modified theory with Pfaffian $P_m$ and bare stiffness $\beta-4h^4$; $m\to\infty$, $Vh^4/\beta^2\to t<\infty$.
- Conclusion: modified normalized gauge measure $\to\mu_\beta$ in total variation; likelihood ratio $\to1$ in $L^p(\mu_\beta)$ for each fixed finite $p\ge1$; $Z_{\rm Maj}(\beta-4h^4,m)/(P_m(I)Z_{\rm pure}(\beta))\to e^{45t/4}$; with the further shift $+5h^4/(2\beta)$ the ratio $\to1$. Extends to common normalized gauge transitions including the submitted history at this period.
- Mass regime: $m\to\infty$ with $m$ of order $s/\sqrt\beta$ when $t>0$ (`:44`). Coupling schedule: October schedule shifted by $-4h^4$.

**L5. Signed source comparison at fixed thermal volume.** NOTE `P/october/physical_measure_comparison.md:3-18`; review `P/wilson/mass_root/physical_measure_comparison_review.md`.
- Hypotheses: fixed four-torus with $V$ sites, $\mu_\beta$ with $\beta=4/g^2$, real $-1\le m\le1$, tree-frame tensors.
- Conclusion, for all sufficiently small $g$ and $0\le k\le6V$:
$$\int\Bigl\lVert\frac{P_{m,2k}(U)}{\int P_m\,d\mu_\beta}-\frac{P_{m,2k}(I)}{P_m(I)}\Bigr\rVert\,d\mu_\beta(U)\le\frac{C_{V,k}}{\log(1/g)} .$$
  For $k=0$ this is a total-variation bound between the signed gauge marginal and $\mu_\beta$.
- Mass regime: $\lvert m\rvert\le1$ fixed interval. Coupling schedule: $g\downarrow0$ at fixed lattice volume (not the October schedule); constants depend on $V$.

**L6. Contraction of signed densities through the October gauge steps.** FORMAL, project Lean, compiled. `P/october/SignedKernel.lean:18-21,44-52`:

```lean
theorem push_signed_distance (h : S.IsKernel β G) (F B : Config G f → X)
    (hF : Integrable F (prior G f)) (hB : Integrable B (prior G f)) :
    (∫ V, ‖S.push β F V - S.push β B V‖ ∂prior G c) ≤
      ∫ U, ‖F U - B U‖ ∂prior G f
theorem history_signed_distance (A : History G) (N p : ℕ)
    (F B : (m : ℕ) → Config G (A.S.side m p) → X)
    (hF : ∀ m, m ≤ N → Integrable (F m) (prior G (A.S.side m p)))
    (hB : ∀ m, m ≤ N → Integrable (B m) (prior G (A.S.side m p)))
    (sF : ∀ m, m < N → F m = (A.levels.clock.op m p).push (A.β N p (m+1)) (F (m+1)))
    (sB : ∀ m, m < N → B m = (A.levels.clock.op m p).push (A.β N p (m+1)) (B (m+1)))
    (m : ℕ) (hm : m ≤ N) :
    (∫ V, ‖F m V - B m V‖ ∂prior G (A.S.side m p)) ≤
      ∫ U, ‖F N U - B N U‖ ∂prior G (A.S.side N p)
```

- $X$ a real normed space; no sign condition on $F,B$; `A.Selected` is not assumed. The proof uses `IsKernel.positive`, `push_integrable`, `push_slice`, `push_integral`, `Levels.transition_mass`.
- NOTE consequences. `P/october/selected_history_comparison.md:21`: L5 pushed through the same kernels keeps the bound $C_V/\log(1/g)$ at every depth. `:23-33`: with $Y=(P_{m,2k}/\mathbb E_\mu P_m)_k$, constants $y$, $e=\mathbb E_\mu\lVert Y-y\rVert$, $M_j=\mathbb E_\mu[Y-y\mid U_j]$: $\mathbb P_\mu\{\max_{0\le j\le N}\lVert M_j\rVert>\eta\}\le e/\eta$ and off this event $\lVert\mathbb E_\mu[Y_k\mid U_j]/\mathbb E_\mu[Y_0\mid U_j]-y_k\rVert\le\eta(1+\lVert y_k\rVert)/(1-\eta)$ at all visited depths. Also invoked in `P/wilson/signed_window/polynomial_bosonic_source_reduction.md:43` and `P/wilson/signed_window/thermal_center_flux_area.md:42`.
- Mass regime and coupling schedule: those of the input densities.

**L7. Bare coupling of the October family in lattice units.** FORMAL, project Lean, compiled.
- `P/october/PureRunning.lean:13-16` `su2_selected_running`: $A$ : `History SUtwo`, `A.Selected`, $N,p:\mathbb N\to\mathbb N$ with $m\le N(m)$ $\Rightarrow(\beta_{N(m),p(m),m}-\bar\beta)/\log(1/a_m)\to11/(3\pi^2)$. `:46-49` `su2_final_running`: same for $\beta_{m,p(m)}$ of the family of any `Spec.Final`.
- `P/october/PhysicalScale.lean:22-27` `su2_running_by_side`: if $\log\mathrm{period}(p_m)/\log(1/a_m)\to r$, $1+r\ne0$, then $\beta_{m,p_m}/\log\ell_m\to\frac{11}{3\pi^2(1+r)}$, $\ell_m$ the lattice side; `:43-46` fixed $p$: limit $11/(3\pi^2)$.
- NOTE `P/october/selected_lattice_curvature.md:16-23`: on that family, at each elementary plaquette, $\lim\beta\,\mathbb E_{\rm Wilson}[1-\tfrac12\operatorname{tr}_{\mathbf2}U_P]=3/4$, and every fixed finite rooted family of scaled plaquettes has the lattice Maxwell law; the same mean holds "at fixed physical period [for] the added adjoint Majorana theory at the same bare couplings and any vanishing mass" (`:23`), and on the narrower sign-controlled mass interval the same fixed-offset Maxwell law.
- Mass regime for the Majorana clause: $m\to0$. Coupling schedule: October schedule.

**L8. Three vanishing position moments of the Majorana gauge Hessian.** NOTE `P/october/wilson_majorana_three_moments.md`; review `P/october/moment_review.md`. October input: Section 1.1 item 7.
- (a) (`:15-47`) $m>0$, trivial links, cover $\mathbb Z^4$: the Hessian of $-\log$ of the normalized Pfaffian is $d^TPd$ with $P$ summable against $e^{\sigma\lvert z\rvert_1}$ for $0<\sigma<\tfrac1{20}\log\frac{4+m}{4}$; with $Q(z)=\mathbf 1_{z=0}\sum_yP(y)$, $\sum_z[d^T(P-Q)d](z)\,p(z)=0$ for $\deg p\le2$. Statement precedes compact gauge integration.
- (b) (`:49-57`) same conclusion coefficientwise for the flat-background Hessian of any fixed finite-support gauge-invariant insertion polynomial with two bounded link derivatives; constants depend on the insertion.
- (c) (`:59-80`) lifted first block $L=D_W+Q^\dagger Q$, $\lvert m\rvert\le1/2592$, $\lVert I-L/\lambda\rVert\le q_{\rm lift}<1$: the three moment cancellations hold on pulled-back coarse probes with $0<\sigma<-\log q_{\rm lift}/320$, including $m=0$.
- (d) (`:82-91`) Cartan probe: $[\kappa^4]H=16I_6$, $[\kappa^6]H=1280I_6$ (168 four-step and 5,120 six-step closed walks).
- Mass regime: (a),(b) fixed $m>0$; (c) $\lvert m\rvert\le1/2592$. Coupling schedule: none enters (`:13`).

**L9. Moment identity after the compact first-block integral.** NOTE `P/october/integrated_gauge_response.md`; review `P/october/integrated_review.md`.
- Hypotheses: first-block extraction of `P/compact_whitening/extraction.md`, thermal seam, $\lvert m\rvert\le1/2592$, fixed coupling on its weak-coupling rectangle, external and retained fermions zero.
- Conclusion (`:34-42`): the cover Hessian of the logarithm of the integrated scalar density is $d^TPd$ with $\sum_z\lvert P(z)\rvert e^{b\lvert z\rvert_1/12}<\infty$, $\widehat P_{pp}(0)=v_{pp}$, $\widehat P_{pq}(0)=v_{pq}/2$ ($p<q$) for the 21 curvature coefficients, and with $Q(z)=\widehat P(0)\mathbf 1_{z=0}$: $\sum_z[D^2\log\rho_{\rm out}-d^TQd](z)\,p(z)=0$ for $\deg p\le2$.
- Mass regime: $\lvert m\rvert\le1/2592$. Coupling schedule: one fixed weak coupling, one block.

**L10. Signed matter polarization.** NOTE `P/october/signed_matter_polarization.md:3-13,48-54`.
- Hypotheses: thermal SU(2) Wilson-Majorana integral, $g_N^2=K/\log N$, $m_N\to0$, $-d_0(4/g_N^2)/2\le m_N\le1/2592$; $H_{\mu\nu,N}(z)$ the mixed derivative of $-\log Z$ in two transported link rotations of the hopping term; $M_N\to\infty$, $R_N/M_N\to\infty$, $R_N\le L_N$.
- Conclusion: $\frac1{\log(R_N/M_N)}\sum_z-\frac{(p\cdot z)^2}{2}[\varphi(z/R_N)-\varphi(z/M_N)]H_{\mu\nu,N}(z)\to\frac{\lvert p\rvert^2\delta_{\mu\nu}-p_\mu p_\nu}{6\pi^2}$; in the convention $\beta=4/g^2$ this is $2/(3\pi^2)=11/(3\pi^2)-3/\pi^2$. Exact identity for bonds sharing no plaquette: $\langle\partial_sS_{\rm g}\,\partial_tS_{\rm g}\rangle_c=-H_{\mu\nu,N}(z)$; in the pure Wilson law the same connected correlation vanishes identically.
- Mass regime: $m_N\to0$ in the signed window. Coupling schedule: $g_N^2=K/\log N$, shrinking physical probes.

**L11. Vacuum normalization through an October gauge history.** NOTE `P/wilson/signed_window/october_all_depth_sea_pressure.md:3-10,32-41`; review `..._review.md`.
- Hypotheses: thermal $N^4$ lattice, fixed $m>0$, $g^2\log N$ in a compact positive interval (includes the October finest coupling at fixed physical period); any finite sequence of the October normalized transition kernels; $p_j,q_j$ the unnormalized depth-$j$ densities started from $e^{-\beta E}$ and $Pe^{-\beta E}$.
- Conclusion: $\forall\eta>0$, under either full history law, $\limsup_N\frac1{Vg^2}\log\Pr\bigl(\max_j\bigl\lvert\frac{\log(q_j/p_j)(U_j)-\log P(I)}{Vg^2}-C(m)\bigr\rvert>\eta\bigr)=-\infty$; both relative entropies are $o(Vg^2)$; chain rule (3) for the conditional laws.
- Mass regime: fixed $m>0$ (diagonal $m=1/k\downarrow0$ at `:45`). Coupling schedule: logarithmic, including the October one.

**L12. One signed source through every October blocking depth.** NOTE `P/wilson/signed_window/october_all_depth_signed_sea_source.md:3-16`.
- Hypotheses: mass, rows and running of `P/wilson/signed_window/signed_nonpositive_sea_mass_response.md` ($m_N=O(g^2)$, logarithmic running); $\nu_0,\nu_2$ vacuum and two-row cofactor measures, $\mu$ the absolute-Pfaffian gauge law; any depth of the October normalized transitions.
- Conclusion: $\lVert\nu_2-(b_R+m_Nd_R)\nu_0-g^2Q_{N,R}\mu\rVert_{\rm TV}=o_R(g^2)$ simultaneously at every depth; in probability $\max_j\lvert[(d\nu_{2,j}/d\nu_{0,j})(U_j)-b_R-m_Nd_R]/g^2-\mathbb E_\mu[Q_{N,R}\mid U_j]\rvert\to0$.

**L13. Registered October insertions jointly with bare grid transports.** FORMAL part, project Lean, compiled, `P/october/RegisteredCylinder.lean:51-55` `registered_cylinder_mesh`: for `C : Family G`, `C.Makes`, degree $d$, $A$, $\varepsilon>0$: $\exists K\ge0$, $\forall^\infty N$, $\forall p$, $\forall v$ with $\lVert v\rVert\le A$, $\forall x,U$: $\lVert C.O\,N\,p\,v\,x\,U\rVert\le a_N^{-d}K\exp(\varepsilon\log(1/a_N))$. `:14-19` `registered_cylinder_bound` is the version with the factor $\sqrt{\widehat\beta_N}^{\,\deg}$.
- NOTE `P/wilson/signed_window/october_grid_registered_fields.md:3-16`; review `october_grid_spin_networks_independent_review.md`. Hypotheses: an SU(2) submitted family, fixed period, a finite rectangular physical grid, a bounded measurable function of the bare grid edges inserted in the submitted separated smear of fixed registered fields. Conclusion: the difference from (product Haar mean) $\times$ (original smear) tends to zero faster than every power of $a$ at each suitable volume; the limit on the same volume extraction is that mean times the unselected continuum row. In the signed Wilson-Majorana interval at the same bare couplings (mass with the stated gap margin) the factor multiplying the Haar mean is the actual signed source marginal.

**L14. Two-point function of the plaquette action.** NOTE `P/october/plaquette_action_two_point.md:3-10`. At any fixed physical period of a submitted SU(2) family: $\lim_{R\to\infty}R^8\lim_{m\to\infty}\beta^2\langle E_0E_{Re_0}\rangle_c=9/\pi^4$ and $\lim_RR^8\lim_m(\log\ell_m)^2\langle E_0E_{Re_0}\rangle_c=81/121$. The first limit "holds also on the signed Wilson-Majorana window at $\beta=4\log N/K$, uniformly in its allowed mass choices" (`:10`).

**L15. Plaquette extremes on the October schedule.** NOTE `P/wilson/signed_window/october_traceless_plaquettes.md:3-7` (pure law, $\beta/\log N\to11/(3\pi^2)$): for fixed $0<d<4-\frac{11}{3\pi^2}[1+20(1-\cos(\pi/8))]$, $\Pr(\forall P:\lvert q_P\rvert>N^{-d})\to0$; for $d>4$, $\Pr(\exists P:\lvert q_P\rvert\le N^{-d})\to0$. With complementary Majorana insertions: `P/wilson/signed_window/four_link_source_extremes.md:3`.

## 4. Obstructions and negative results stated by the project

**N1. Slope mismatch.** FORMAL, project Lean, compiled, `P/october/PureRunning.lean:35-38`:

```lean
theorem su2_selected_excess (A : History SUtwo) (h : A.Selected)
    (N p : ℕ → ℕ) (hN : ∀ m, m ≤ N m) :
    Tendsto (fun m => (A.β (N m) (p m) m - A.levels.clock.bar) / A.S.scale m -
      3 / Real.pi ^ 2) atTop (𝓝 (2 / (3 * Real.pi ^ 2)))
```

NOTE `P/october/selected_history_comparison.md:11`: $3/\pi^2$ is the Wilson-Majorana one-loop coefficient for $\beta=4/g^2$ (`P/october/reconstruction.md:42-48`); the identity "proves a mismatch if that coefficient is proposed as the slope of the unchanged pure calendar".

**N2. The October induction is tied to the pure density and to one slope.** FORMAL pointers: Section 1.1 items 5 and 8. NOTE `P/october/reconstruction.md:40`: `starts` fixes the input to $e^{-\beta E}$, `steps` controls that input; reuse "requires a source-preserving comparison or new estimates for the entire joint gauge-fermion density through the scale iteration, including its partition normalization". NOTE `P/wilson/saturated_rough_field.md:28-30`: ratio of slopes $9/11$; a shift $\delta\log L$ of the clock "does not preserve `Relays.link` ... or `Starter.raw`" and "cannot be absorbed as a remainder sublinear in the accumulated logarithmic scale"; `Activities` has real codomain.

**N3. No comparison of source minors with the vacuum Pfaffian on rough fields.** NOTE `P/wilson/saturated_rough_field.md:5-7,24`. Flat links with temporal seam holonomy $i\sigma_3$ and one spatial link multiplied by $-I$: $S_W=48$, all adjoint hoppings as on the flat field, $P_0=0$ to order four while a one-site gauge-invariant minor $P_{0,O}>0$; for every $K$ there is a positive-Haar-mass neighbourhood with $\operatorname{Re}P_{0,O}>KP_0$. "No mass-uniform pointwise comparison, or comparison for all hard subevents of these rough plaquettes, can use a bounded multiple of the original physical vacuum Pfaffian as its only source weight."

**N4. One-edge obstruction at the second compact step.** NOTE `P/gauge_running/center_flip_obstruction.md:3-19`; `P/README.md:55`. Coarse $6^4$ torus, $\lvert m\rvert\le1/2592$, $V^\pm$ differing by one link $-I$: $-8/g^2\le\log\rho(V^-)-\log\rho(V^+)\le8/g^2$ while $S_1(V^-)-S_1(V^+)=48$ for both references; the full-compact cap and fixed-radius GOOD condition cannot both hold for the next scalar with the prescribed reference and the 21 anchored curvature rows, for any positive next stiffness.

**N5. Sharpness of the same-cutoff comparison.** NOTE `P/october/physical_measure_comparison.md:20`. For $m$ near $0$ the total variation between the signed gauge marginal and $\mu_\beta$ lies between $c_V/\log(1/g)$ and $C_V/\log(1/g)$; at $m=0$ the flat field with temporal holonomy $i\sigma_3$ has $P_0=0<P_0(I)$.

**N6. Free limits.**
- (a) NOTE `P/wilson/mass_root/simultaneous_free_hierarchy.md:3-12,20-30`; `P/README.md:65`. $0<g\le\exp[-\exp(N^5)]$, $\lvert m\rvert\le M/N^4$, $\mu_\beta$ with $\beta=4/g^2$: $\max_{0\le k\le6V}\int\lVert P_{m,2k}(U)/\!\int P_m\,d\mu_\beta-P_{m,2k}(I)/P_m(I)\rVert\,d\mu_\beta\le\exp(CV\log N)/\log(1/g)$; smooth gluino rows converge to massless free thermal Pfaffians; products of Wilson loops of total length $\le N^d$ converge to the equal mixture over the sixteen central seams. Closing sentence: "The interaction-sensitive continuum criterion requires a different control of the gauge running."
- (b) NOTE `P/wilson/signed_window/uv_supercurrent_limit.md:3`; `P/README.md:103`. $g_N^2=K/\log N$, $m_N\to0$, $-d_0(\beta)/2\le m_N\le1/2592$: $\exists L_N\to\infty$, $L_N\le\sqrt N$, such that for every $R_N\to\infty$, $R_N\le L_N$, all smooth compactly supported rooted gluino and plaquette sources of fixed degree converge to the three-colour free Maxwell-Majorana hierarchy on $\mathbb R^4$; physical scale $\ell R_N/N\to0$.
- (c) On the October schedule at fixed physical period: L7 (mean $3/4$, lattice Maxwell law) and L14 (Wick value $9/\pi^4$). `P/october/selected_lattice_curvature.md:23`: "An interacting SUSY continuum witness with the Majorana field requires its own coupling and mass trajectory."
- (d) NOTE `P/wilson/mass_root/thermal_center_limit.md:3-10`. Fixed torus, $g\downarrow0$: $c_Vg^{9V-3}\log(1/g)\le Z_{\rm gauge}\le C_Vg^{9V-3}\log(1/g)$; normalized pure integrals of Lipschitz gauge-invariant tests converge to the average over the sixteen central flat holonomies with error $\le C_V\operatorname{Lip}(f)/\log(1/g)$.

**N7. Haar limits of bare thin loops.**
- (a) NOTE `P/wilson/signed_window/physical_thin_holonomy.md:3-7`; review `..._review.md`; `P/README.md:231`. $N^4$ thermal lattice, $\beta$ between positive multiples of $\log N$, $\lvert m\rvert\le1/2592$, $m+D_N\ge\eta D_N$; a loop containing a straight segment of length $\ge cN$ traversed once. The signed marginal of the holonomy $W$ converges to Haar in total variation with error $<N^{-A}$ for every $A$. "The same holds in the submitted pure Wilson family at each fixed physical period." Jointly with all unmarked links and with fixed-degree gluino insertions at distance $\ge R=\lceil(1+\beta)(\log N)^2\rceil$.
- (b) NOTE `P/wilson/signed_window/loop_stiffness_condition.md:3-11`. Temporal rectangle of fixed physical dimensions, target $0<u<1$: every solution of $\langle q_W\rangle=u$ on the branch above $b\log N$ has $c_uN\le\beta\le C_uN^4$ (pure Wilson) and $c_{u,b}\sqrt{N/\log N}\le\beta\le C_uN^4$ (Wilson-Majorana at $m=0$); "bare coupling violates the submitted logarithmic running".
- (c) NOTE `P/wilson/signed_window/october_grid_registered_fields.md:5`: "any bare single traversal of a simple macroscopic rectangle in a nontrivial character gives zero against all registered separated field smears."
- (d) NOTE `P/wilson/signed_window/physical_thin_grid.md:3-5`, `P/wilson/signed_window/mesoscopic_grid_white_noise.md:3-7`: product Haar limits for the $4H^4$ grid edges, pure October family and signed interval; shrinking grids require $b/[(1+\beta)\log s]\to\infty$ (pure), $b/[(1+\beta)^2(\log s)^2]\to\infty$ (signed).

**N8. Failure of hard plaquette admissibility on the October stiffness.** NOTE `P/wilson/signed_window/fundamental_admissibility_window.md:20`. With $\beta/\log N\to b=11/(3\pi^2)$ ("effective $K=12\pi^2/11$"): for every $0<r<\pi/2$, $\Pr(q_P>\cos r\ \forall P)\to0$; for $0<d<4-6b(1-\cos r)$ the probability that all adjoint chords are $\le2\sin r$ is $\le\exp(-N^d)$; the maximal adjoint chord tends to $2$ in probability; the same for the absolute-vacuum law with the adjoint Majorana field on the sign window. See also L15.

**N9. The moment identities do not determine the Ward mass.** NOTE `P/wilson/mass_root/taniguchi_mass.md:31-41`. Kernel family $P_t=(I+t\Delta)I_6$, $t\ge0$, has the zero-frequency coefficient of $P_0$; the one-loop mass coefficient satisfies $c(0)-c(t)=2t\int\frac{1+4W/D}{1+2tW}\frac{d^4k}{(2\pi)^4}\ge\frac{2t}{1+16t}>0$. "The exact October moment identities survive this finite deformation, whereas the one-loop Wilson mass counterterm changes."

**N10. Limits of the positive comparison L3.** NOTE `P/october/compact_stiffness_comparison.md:35` ("A transfer of the submitted continuum source rows would require bounds for their signed or complex insertions and relative partitions in the same limits"); `:48` (normalized Pfaffian converges uniformly to one exactly when $s/(4+m)\to0$); review `:13` (for $t>0$ the configurationwise log oscillation is $12t\beta(1+o(1))$ and diverges).

**N11. Scope of the heavy recovery L2.** NOTE `P/october/heavy_gluino_recovery.md:3` ("The bare gluino mass here diverges"), `:25` ("The fermionic hierarchy needed for massless supersymmetry is an independent construction").

**N12. October localization interface.** NOTE `P/october/moment_review.md:13-15`, citing `S/YM/Planned/ATOM_REGULAR_ESTIMATE/Localization.lean:91-116` and `S/YM/RemainderComparison/Relative.lean:130-139`: `Calls.actual` "asks for an equality with the full conditional push at every coarse configuration and for absolute summability"; "Neither result converts a fixed-real-background cumulant into a complete intrinsic complex analytic expansion with shrinking supports."

**N13. Scope of L8.** NOTE `P/october/wilson_majorana_three_moments.md:47` ("No uniform positive lower bound for the strip width in (3) follows as $m\downarrow0$"), `:93` (the positive-mass conditional Hessian does not supply the covariance of first variations, "the interacting critical-mass trajectory, or bounds uniform in the number of insertions").

**N14. Scope of L6, L11, L12.** NOTE `P/october/selected_history_comparison.md:33` ("They give no pointwise bound at an arbitrary prescribed exceptional gauge field"), `:35` ("The critical interacting sequence at physical logarithmic running still requires the corresponding finest-level signed comparison or estimates for the new running measure"); `P/wilson/signed_window/october_all_depth_sea_pressure.md:45`; `P/wilson/signed_window/october_all_depth_signed_sea_source.md:31`.

**N15. Scope of L10.** NOTE `P/october/signed_matter_polarization.md:55`: "A full effective gauge coupling on a fixed physical interval also requires variation of the gauge action, the mixed responses and control of the scale iteration."

**N16. Local positive gauge law.** NOTE `P/wilson/signed_window/local_gauge_law.md:61`: applying the October continuum theorem to the resulting law "would require comparing the resulting multi-plaquette action, hard box constraints and coupling flow with its Wilson family. No such continuum identification is used here."

**N17. Pure trace test.** NOTE `P/october/reconstruction.md:36`: "An intrinsic spectral mass does not follow from this test." `:61`: the nested stress calculation "supplies no coincident stress contact or supercurrent algebra".

**N18. Public fermion material.** NOTE `P/october/public_fermion_sources.md:3`: the public group page provides no QCD proof package applicable to the adjoint Majorana construction (dated 24 November 2026).

**N19. Status of the October lemma behind L8, L9.** DERIVED (this digest): `YM.WilsonBulk.normalized` is `outside` the headline proof terms (Section 1.1 item 7) and its module had not been compiled locally in the snapshot of Section 2.1; `P/october/wilson_majorana_three_moments.md:93` records "The October theorem is Lean source."

## 5. Inconsistencies between project files (existence and bookkeeping only)

- `P/README.md:109` ("nineteen" review modules) versus `P/october/review_progress.json` (`completed: 35`).
- `P/october/wilson_majorana_three_moments.md:13` links `Blind.lean#L24-L30` as "Blind definition"; in the local source line 30 is `DegLess` and `Blind` is at line 116.
- `P/october/su2_dimension_and_trace.md:30` ("the two witness modules had only been source-checked") agrees with the absence of `CommonWitness.olean` and `SU2TraceWitness.olean`; `P/README.md:7` calls `CommonWitness.lean` "The Lean corollary" without a compile receipt.
- Files present in `W/october-geometry/` and absent from the branch head: `ScalarOPEWithSpectators.lean` (+`.olean`, log with three declarations), `trace_calibration_words.md`, `trace_with_spectators.md` and their reviews (timestamps 20:23-20:32 -0800).

## 6. Existence check of cited October files

DERIVED: all GitHub links to commit `b379615f…` in `P/README.md`, the 21 `P/october/*.md` files and the 33 `P/wilson/**`, `P/gauge_running/**` notes opened for this digest were resolved against the local tree. 50 distinct targets (38 distinct paths; a target is a path or a path with a line range); 50 exist and every cited line range lies within the file length. Targets: `K/checks/{AcceptanceSpec,CombinedAcceptance,LGTWilsonBridge,OPECheck,OPESpec}.lean`; `K/docs/examples/{LatticeAndScale,LeadingTrace,TranslationWard}-20261028.lean`; `K/evidence`; `S/{ChallengeSpec,ConcreteSU2,Construction,PublicWilson,Solution,WilsonBridge}.lean`; `S/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Pattern.lean`; `S/YM/AnalyticNext/CONNECTED_LOG_IDENTITY/KReceipts.lean`; `S/YM/Examples/SU2.lean`; `S/YM/Extraction/LatticeFamily.lean`; `S/YM/Gauge/Colors.lean`; `S/YM/Labels/Reference.lean`; `S/YM/Lattice/Path.lean`; `S/YM/Nonperturbative/Continuum.lean`; `S/YM/Planned/ATOM_REGULAR_ESTIMATE/Localization.lean`; `S/YM/Primitives/SMALL_FIELD_EXTERIOR/Wall.lean`; `S/YM/RG/{Activities,History}.lean`; `S/YM/RemainderComparison/Relative.lean`; `S/YM/Shoot/Criteria.lean`; `S/YM/Source/{Construction,Insertion,Local}.lean`; `S/YM/TraceExtension/{LogScaling,WilsonTrace}.lean`; `S/YM/WilsonBulk/Grid/Blind.lean`; `S/YM/WilsonBulk/Vacuum/Quadratic.lean`; `S/YM/Work/D01.lean`.

## 7. Dependence on the pure-gauge measure

Locations only.

**(i) Positivity of the Wilson Boltzmann weight / probability law.**
- `S/PublicWilson.lean:29-33` `wilsonLaw` (normalized density of $e^{-\beta E}$ against product Haar); `S/YM/Wilson/Law.lean:58` `bare`.
- `S/YM/RG/Block.lean:158-163` `IsKernel.positive`, `IsKernel.total`; `S/YM/RG/Push.lean:37-43` `push_integral`; `S/YM/RG/History.lean:242-249` `partition_eq` (uses `starts` and `push_integral`).
- `P/october/SignedKernel.lean:38` (`h.positive U V` in `push_signed_distance`), `:57` (`transition_mass`).
- `P/october/HeavySeaRows.lean:14` (`[IsProbabilityMeasure μ]`).
- `P/october/heavy_gluino_recovery.md:11` (interval $[e^{-2\delta},e^{2\delta}]$ under the Wilson probability, inherited by conditional expectations of the positive kernels).
- `P/october/compact_stiffness_comparison.md:29` ("By positivity, the two comparisons survive at every depth"); `P/october/heavy_stiffness_match.md:36` (Hölder under the positive pure gauge probability).
- `P/october/selected_lattice_curvature.md:16` ("The positive pure log partition is convex").
- `P/october/selected_history_comparison.md:23-33` (martingale under the positive reference chain).
- `P/wilson/signed_window/october_all_depth_sea_pressure.md:32` ("Kernel positivity and normalization are the only October transition properties used").
- `P/wilson/signed_window/physical_thin_holonomy.md:29`, `loop_stiffness_condition.md:25`, `october_traceless_plaquettes.md:9-22` (independent positive conditional one-link laws in the pure theory).
- `P/october/integrated_gauge_response.md:25-30` (covariance formula under "the positive lifted scalar expectation").

**(ii) Absence of Grassmann variables.**
- `S/YM/RG/History.lean:237` (`starts`: input density `bare`), `:179` (`Rep.eval` real-valued), `S/YM/RG/Activities.lean:62-66` (`E K : ℕ → Config G n → ℝ`), `S/YM/Shoot/Criteria.lean:93-96` (`Starter.raw`).
- `S/PublicWilson.lean:45-46` (`insertion : Token → Site → Configuration → ℂ`), `:54-57` (`finiteMoment` as an ordinary integral of a product of functions).
- `P/october/reconstruction.md:40` (higher-degree complementary Pfaffians survive where the vacuum Pfaffian vanishes).
- `P/wilson/saturated_rough_field.md:24,28`.
- `P/october/signed_matter_polarization.md:48` (the gauge-force connected correlation vanishes in the pure law "in the absence of a fermion factor").
- `P/october/SignedKernel.lean:13` (the project's replacement: densities valued in a real normed space $X$ of source coefficients).

**(iii) Reflection positivity of a bosonic measure.**
- `K/checks/ReflectionPositivity.lean:17-24` `YMOSBridge.compact_reflection_positive` (derived from `(F.phase.phase.states F.α.atPoint).onTests.2`), `:37` `reflection_positive_family`, `:48` `E2_reflection_positive`; compiled locally (`P/october/review_progress.json`, module `ReflectionPositivity`). `K/checks/ReflectionTransport.lean`.
- `P/october/reconstruction.md:18` (E0-E4 for the selected centered stress-trace scalar), `:36` (positivity in the selected phase, nonnegativity in all phases).
- `P/october/trace_spectrum_and_wick.md:3` (time-axis correlation as Laplace transform of a positive energy-momentum measure); `P/october/trace_invariant_mass_and_subtractions.md:3` (positive Lorentz-invariant spectral measure); `P/october/TraceSpectrum.lean:16` (hypothesis `TraceSpectrum F μ`).
- `P/october/heavy_stiffness_match.md:20,36` and `P/october/plaquette_action_two_point.md:12` (positive temporal Wilson-kernel / electric convolution bound in the pure transfer).

**(iv) The specific coupling slope.**
- `S/YM/Gauge/Colors.lean:184` (`slopeConstant`), `S/YM/RG/History.lean:79` (`hatBeta`), `:223-227` (`Transfer`), `:229-230` (`Running`), `S/YM/Shoot/Criteria.lean:90` (`Relays.drift`).
- `P/october/SU2Dimension.lean:160,173`; `P/october/PureRunning.lean:13-16,35-38`; `P/october/PhysicalScale.lean:22-27,43-46`; `P/october/RegisteredCylinder.lean:57,67-73` (uses `G.slopeConstant` and `hatBeta`).
- `P/october/selected_lattice_curvature.md:7-12`; `P/october/plaquette_action_two_point.md:33` ($81/121=(9/\pi^4)(3\pi^2/11)^2$); `P/october/compact_stiffness_comparison.md:57` and `P/october/heavy_stiffness_match.md:14` ($\beta$ grows as $\log s$); `P/wilson/signed_window/october_traceless_plaquettes.md:3-7`; `P/wilson/signed_window/fundamental_admissibility_window.md:20`; `P/wilson/signed_window/october_grid_registered_fields.md:7,14`.
- `P/october/reconstruction.md:42-48`, `P/october/signed_matter_polarization.md:50-54`, `P/wilson/saturated_rough_field.md:30` (difference $2/(3\pi^2)$, ratio $9/11$).

**(v) Absence of a relevant parameter such as a fermion mass.**
- `S/PublicWilson.lean:35-46` (`WilsonFamily` fields: `period`, `denominator`, `beta`, `haar`, `Token`, `insertion`); `S/YM/RG/History.lean:165-171` (`Rep` carries the scalars `beta`, `v` only), `:211` (`History.β`).
- `P/october/reconstruction.md:40` ("including its partition normalization"); `P/october/selected_lattice_curvature.md:23`; `P/october/selected_history_comparison.md:35`.
- `P/wilson/mass_root/taniguchi_mass.md:31-41` (N9).
- `P/october/wilson_majorana_three_moments.md:47` (strip width not uniform as $m\downarrow0$).
- `P/october/heavy_gluino_recovery.md:3,25`, `P/october/heavy_stiffness_match.md:44` (links obtained only at $m\to\infty$).
- `P/october/physical_measure_comparison.md:20` (zero of $P_0$ at an exceptional flat holonomy).

**(vi) Restriction to gauge-invariant bosonic observables.**
- `S/ChallengeSpec.lean:15-22` (`WilsonRegularity.continuous`, `invariant`, `localSupport` of `insertion`); `S/PublicWilson.lean:73` (`SeparatedTest`, tests supported off coincidences), `:85-90` (`Converges`).
- `K/checks/CompletenessAudit.lean` (declarations `raw_register_exhaustive`, `local_field_content`, `registered_words_dense` listed in `P/october/review_progress.json`); `P/october/reconstruction.md:18` ("Every registered gauge-invariant polynomial belongs to a finite degree").
- `P/october/HeavySeaRows.lean:32-44` (`reweightedMoment`, `reweightedSmear` built from `C.insertion` only); `P/october/heavy_gluino_recovery.md:17,25`.
- `P/october/RegisteredCylinder.lean:14-19`; `P/wilson/signed_window/october_grid_registered_fields.md:5,7`.
- `P/october/wilson_majorana_three_moments.md:51` (fixed finite-support gauge-invariant insertion polynomials); `P/october/compact_stiffness_comparison.md:35`.

## 8. Not read

- Project branch: of 739 files, read in full: `README.md`; all 48 files of `october/` except the bodies of `check_october_moments_independent.py`, `verify_majorana_flat_response.py`, `verify_heavy_stiffness_match.py`, `check_su2_trace` and the proof bodies of `SU2Dimension.lean`, `TranslationShells.lean`, `NestedEuclideanShells.lean` (statements only); `wilson/signed_window/{october_all_depth_sea_pressure,october_all_depth_signed_sea_source,october_grid_registered_fields,october_traceless_plaquettes,physical_thin_holonomy,loop_stiffness_condition}.md`; `wilson/mass_root/simultaneous_free_hierarchy.md`.
- Read only in part (opening statement and the passages mentioning October): `wilson/saturated_rough_field.md`, `wilson/moving_coarse_window.md`, `wilson/moving_window_and_saturation_review.md`, `wilson/mass_root/{taniguchi_mass,thermal_center_limit,physical_measure_comparison_review}.md`, `wilson/signed_window/{fundamental_admissibility_window,uv_supercurrent_limit,physical_thin_grid,mesoscopic_grid_white_noise,mesoscopic_grid_white_noise_review,grid_spin_networks,adjoint_curvature_small_ball,local_gauge_law,polynomial_bosonic_source_reduction,thermal_center_flux_area,mesoscopic_shear_spectrum,mesoscopic_stress_multiplet,mesoscopic_supercurrent_shells,four_link_source_extremes}.md`, `gauge_running/center_flip_obstruction.md`.
- Not read: `wilson/signed_window/{october_all_depth_sea_pressure_review,october_grid_spin_networks_independent_review,physical_thin_holonomy_review}.md`, `wilson/mass_root/simultaneous_signed_ward.md`, `gauge_running/constant_flux_obstruction.md` (extracted, not opened); all other files of `wilson/` (about 410 of 440), all of `native/` (190), `compact_whitening/` (13), `gauge_running/` (29 others), `collar/`, `actual_later/`, `history_scalar/`, `stationary_response/`. Project notes outside the directory that these files cite (`stage30_20261124`, `stage35_followup_20261124`, `stage40_*`, `milestones/`).
- Other branches of the project repository, including `work/85-october-recovery`.
- October source: only the lines quoted in Section 1.1 (`ChallengeSpec.lean` 1-60, 140-190; `Construction.lean`; `ConcreteSU2.lean`; `Solution.lean`; `PublicWilson.lean` 15-92; `YM/RG/History.lean` 60-90, 160-251; `YM/RG/Block.lean` 70-82, 150-170; `YM/RG/Push.lean` 1-45; `YM/RG/Activities.lean` 58-70; `YM/Shoot/Criteria.lean` 80-98; `YM/Gauge/Colors.lean` 176-186; `YM/Lattice/Scale.lean` 100-120; `YM/WilsonBulk/Vacuum/Quadratic.lean` 1-55; `YM/WilsonBulk/Grid/Blind.lean` 15-35, 108-122; `YM/Primitives/SMALL_FIELD_EXTERIOR/Wall.lean` 48-60). The other cited October files were checked for existence only. No proof body of the October induction was read.
- Review package: `checks/OPESpec.lean` and `checks/ReflectionPositivity.lean` (statements); all other `checks/*.lean`, `docs/*.md`, `docs/examples/*.lean`, `evidence/`, `verification/` contents not read. `S/verification/declaration-usage.tsv` queried for 14 declarations only.
- Assessment text: §4.3, the opening of §7.2, §7.4 and the table of §12.2 only.
- Local logs: `submission-build.log` parsed for `Built` lines and `error` only (warning texts not analysed); `dependency-cache.log` tail only; tool build logs not read; `W/*-replay.log` other than the head and tail of `stiffness-replay.log`; `W/october-geometry/` files absent from the branch (Section 5) not read beyond one log.
