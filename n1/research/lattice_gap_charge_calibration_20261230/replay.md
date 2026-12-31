# Reproducing the checks

Author-side verification, 30–31 December 2026 UTC.
Operator `chidafenxiaogui-alt` with OpenAI Codex (GPT-6).
Independent review of the submitted head is requested.

## Inputs

* Original notes at [dcfd5ecebb8be62e4e0338986f94481a060ea11c](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/dcfd5ecebb8be62e4e0338986f94481a060ea11c).
  The [226-source manifest](UPSTREAM.tsv) is for
  [54b281ad0786a17e715625423fbc78caedd06356](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/54b281ad0786a17e715625423fbc78caedd06356). Columns are import name, SHA-256
  and repository-relative path. It covers the relevant DAG and U05
  chains, including `Recon.Proof.Partition`. We compile
  the indicated closure. No project aggregate proof is being claimed.
* Use the [XuGap package](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/54b281ad0786a17e715625423fbc78caedd06356/n1/research/mass_gap_formal_20261227/lake-manifest.json),
  Lean 4.19.0, Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`
  and the other eight libraries pinned there. The checker compares
  the package files and each dependency HEAD. The pinned library
  objects are reused for elaboration.
* Use [the historical scope](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/54b281ad0786a17e715625423fbc78caedd06356/n1/research/gap_of_theory_20261227/ROOT_PINNED_HISTORICAL_SCOPE.md)
  for the existing GoT imports, including the original `D4Bridge.NativeProjection`.
  The historical [verifier](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3eff9b49f71c7342e4506a3a77fe5f5326bd45fb/n1/research/gap_of_theory_20261227/verify.py) and inputs are at
  [3eff9b49f71c7342e4506a3a77fe5f5326bd45fb](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/3eff9b49f71c7342e4506a3a77fe5f5326bd45fb). Later main files can fail its
  source lock. The GoT statement packages a conditional implication.

## Commands

Below `repo` is the repository at the PR head with the pinned
dependencies built in the XuGap package. I used an equivalent separate
package checkout with those same package files and dependency revisions.
The verification commands are the ones run. The setup lines illustrate
the paths with a fresh historical worktree and an unused output path.
A shallow clone must contain the historical commit first.

```sh
repo=$(git rev-parse --show-toplevel)
packet="$repo/n1/research/lattice_gap_charge_calibration_20261230"
PROJECT="$repo/n1/research/mass_gap_formal_20261227"
WORK=$(mktemp -d)
git -C "$repo" worktree add --detach "$WORK/got-src" 3eff9b49f71c7342e4506a3a77fe5f5326bd45fb
old="$WORK/got-src/n1/research/mass_gap_formal_20261227"
cmp "$old/lake-manifest.json" "$PROJECT/lake-manifest.json"
cmp "$old/lean-toolchain" "$PROJECT/lean-toolchain"
ln -s "$PROJECT/.lake" "$old/.lake"

cd "$WORK/got-src"
python3 -I -B n1/research/gap_of_theory_20261227/verify.py --out "$WORK/got" --jobs 4

cd "$PROJECT"
python3 -I -B -W error "$packet/verify.py" --sources-only
nice -n 10 python3 -I -B -W error "$packet/verify.py" --jobs 4 --objects "$WORK/got"
```

The historical build exited 0. It compiled 206 modules and 1,901
pinned upstream modules. Its own replay reported the following.

```text
replay: 2107 project modules, 10051 in all; 71184 constants
replay: the kernel accepts GoT.gapOfTheory : GoT.Stmt.Root; axioms #[propext, Classical.choice, Quot.sound]
```

[verify.py](verify.py) checks the historical source roster
against SHA-256 `e4e841396667a2921b4800774dc7b84ca3e5be09073770957aa62e94ed18b6a0`
and exposes those objects only as inputs. Rebuild them using the
historical command above for a source replay. A roster digest alone
does not authenticate preexisting binary objects. The local build pins
the SHA-256 of `UPSTREAM.tsv` to
`773463eea8f4733293369ed95f4ff7a6ba34a6d915b2222dfd86cb6b5a8141d1`.
It compiles each of those paths from source with `lean -j1 --trust=0`.
New modules and a generated `Joint.lean` additionally use
`-DwarningAsError=true`. Every local theorem has a `#print axioms`
in its module and a second one in the joint client.

[The replay driver](ReplayDriver.lean.in) is appended to the loader and
kernel routines of [Replay.lean](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/54b281ad0786a17e715625423fbc78caedd06356/n1/research/gap_of_theory_20261227/Replay.lean) up to `def main`
(SHA-256 of the original file
`3308f5939df3add0b4bc408e6719f9056d9385948560408fb86aaa7d5a433ad9`).
It checks the source module and theorem kind of each root, rejects
unsafe, partial and native-evaluation dependencies, replays their full
closure starting with an empty kernel and compares the declarations.

## Author receipt

Both local checker commands exited 0. All 226 imported source files,
50 new modules and the joint client compiled successfully.
The request for kernel verification also exited 0. Extracts from stdout
follow.

```text
source closure 226 upstream, 50 local modules, 186 roots
checked source roster of 2107 historical modules
Lean (version 4.19.0, arm64-apple-darwin23.6.0, commit 6caaee842e94, Release)
277 exit 0 Joint
PASS individual and joint 186
kernel input 186 roots, 43039 constants
kernel accepted 186 roots, axioms #[propext, Classical.choice, Quot.sound]
```

For every theorem named below the individual and joint `#print axioms`
sets both equal `[propext, Classical.choice, Quot.sound]`. The normalized
lines emitted by the checker, selected with `grep '^ChargeCalibration\.'`
including final LF in file and source order, have SHA-256
`b2cf8f05eadbeb1227fe4dacdb09d57ebed342134e1942e95afe1ce556efa429`.

| Module | Count | Theorems in `ChargeCalibration` |
|---|---:|---|
| [ActionRows](ChargeCalibration/ActionRows.lean) | 2 | `cancel_scalar`, `sample_limit` |
| [Adaptive](ChargeCalibration/Adaptive.lean) | 3 | `weight_one`, `allowance_nonneg`, `cell_bound` |
| [BareWord](ChargeCalibration/BareWord.lean) | 7 | `bare_good`, `empty_A`, `empty_P`, `bare_value`, `bare_A`, `bare_P`, `value_sum` |
| [Calibration](ChargeCalibration/Calibration.lean) | 4 | `relative_flux`, `relative_identity`, `action_error`, `calibrate` |
| [Cell](ChargeCalibration/Cell.lean) | 5 | `cutoff_exists`, `toll_nonneg`, `overhead_pos`, `admitted`, `select_level` |
| [Clifford](ChargeCalibration/Clifford.lean) | 4 | `move_charge`, `gamma_pair`, `commute_slash`, `slash_sq` |
| [Columns](ChargeCalibration/Columns.lean) | 4 | `vector_unit`, `column_norm`, `size_pos`, `one_step` |
| [Comparison](ChargeCalibration/Comparison.lean) | 3 | `cell_error`, `wick_error`, `resolved_error` |
| [Contact](ChargeCalibration/Contact.lean) | 3 | `contrast_eq`, `literal_identity`, `contact_identity` |
| [Current](ChargeCalibration/Current.lean) | 3 | `sum_normal`, `angular_eq`, `divergence_entry` |
| [Deficit](ChargeCalibration/Deficit.lean) | 5 | `upper_exists`, `deficit_floor`, `physical_units`, `shifted_nonneg`, `recover_exponent` |
| [DivideSpeed](ChargeCalibration/DivideSpeed.lean) | 2 | `remove_speed`, `trace_limit` |
| [Enlarge](ChargeCalibration/Enlarge.lean) | 5 | `enlarge_term`, `enlarge_row`, `enlarge_panel`, `enlarge_experiment`, `weight_mono` |
| [Ensembles](ChargeCalibration/Ensembles.lean) | 3 | `plain_derivative`, `twisted_derivative`, `ratio_derivative` |
| [FiniteScale](ChargeCalibration/FiniteScale.lean) | 5 | `level_comparison`, `level_lower`, `finite_scale`, `weighted_lower`, `action_pos` |
| [Flux](ChargeCalibration/Flux.lean) | 4 | `separate_leading`, `four_terms`, `mixing_budget`, `flux_error` |
| [FrameChange](ChargeCalibration/FrameChange.lean) | 7 | `charge_inverse`, `checker_sign`, `dotted_inverse`, `rotated_gamma`, `literal_eq`, `change_dotted`, `time_entry` |
| [FreeInput](ChargeCalibration/FreeInput.lean) | 4 | `testT_ne`, `flux_constant`, `physical_constant`, `physical_calibration` |
| [FreeKernel](ChargeCalibration/FreeKernel.lean) | 2 | `radial_derivative`, `contracted_re` |
| [Gain](ChargeCalibration/Gain.lean) | 6 | `base_gt`, `lower_pos`, `loss_pair`, `size_gain`, `gain_floor`, `calibrated_lower` |
| [Growth](ChargeCalibration/Growth.lean) | 4 | `constant_nonneg`, `one_box`, `growth_of_upper`, `energyGrowth` |
| [Insertion](ChargeCalibration/Insertion.lean) | 2 | `extract_count`, `insertion_formula` |
| [LatticeEnergy](ChargeCalibration/LatticeEnergy.lean) | 3 | `positive_plain`, `finite_energy`, `energy_from_sample` |
| [LatticeTrace](ChargeCalibration/LatticeTrace.lean) | 2 | `diagonal_sum`, `trace_of_lattice` |
| [Law](ChargeCalibration/Law.lean) | 3 | `one_good`, `value_add`, `value_smul` |
| [Measurements](ChargeCalibration/Measurements.lean) | 2 | `divide_word`, `measure_both` |
| [Mixing](ChargeCalibration/Mixing.lean) | 4 | `test_floor`, `transverse`, `current_floor`, `small_error` |
| [Normal](ChargeCalibration/Normal.lean) | 3 | `combined_sandwich`, `normal_sandwich`, `combined_trace` |
| [Normalization](ChargeCalibration/Normalization.lean) | 4 | `gain_pos`, `flux_rescaled`, `normalized_conservation`, `scaled_flux` |
| [Panel](ChargeCalibration/Panel.lean) | 2 | `panel_error`, `mass_bound` |
| [Plaquettes](ChargeCalibration/Plaquettes.lean) | 4 | `square_count`, `bare_eq`, `density_exp`, `continuous_action` |
| [Realization](ChargeCalibration/Realization.lean) | 2 | `cancel_units`, `energy_eq` |
| [Reference](ChargeCalibration/Reference.lean) | 6 | `lead_ne`, `amplification_pos`, `budget_one`, `threshold_pos`, `threshold_pay`, `compared_add` |
| [Reflection](ChargeCalibration/Reflection.lean) | 4 | `mix_eq`, `mix_gamma`, `normal_gradient`, `mix_gradient` |
| [Relative](ChargeCalibration/Relative.lean) | 3 | `scale_test`, `relative_errors`, `relative_close` |
| [Sandwich](ChargeCalibration/Sandwich.lean) | 3 | `sandwich_slash`, `sandwich_gamma`, `slash_sandwich` |
| [Smear](ChargeCalibration/Smear.lean) | 5 | `point_ne`, `off_origin`, `contracted_integrable`, `floorZ_pos`, `smeared_floor` |
| [SmearedCurrent](ChargeCalibration/SmearedCurrent.lean) | 3 | `normal_unit`, `testT_eq`, `testT_floor` |
| [SmearedPair](ChargeCalibration/SmearedPair.lean) | 4 | `wick_derivative`, `testZ_eq`, `testZ_floor`, `testZ_ne` |
| [Source](ChargeCalibration/Source.lean) | 3 | `volume_nonneg`, `choose_cell`, `shift_experiment` |
| [Speed](ChargeCalibration/Speed.lean) | 3 | `on_disk`, `speed_derivative`, `speed_floor` |
| [Spin](ChargeCalibration/Spin.lean) | 4 | `spin_table`, `spin_sum`, `spin_independent`, `real_independent` |
| [Stability](ChargeCalibration/Stability.lean) | 3 | `exact_error`, `stable_action`, `two_sided` |
| [Stencil](ChargeCalibration/Stencil.lean) | 5 | `stress_good`, `main_good`, `residual_good`, `split_word`, `read_diagonal` |
| [Stress](ChargeCalibration/Stress.lean) | 4 | `realFrame_sum`, `realFrame_axis`, `stress_real`, `stress_values` |
| [Tilt](ChargeCalibration/Tilt.lean) | 3 | `tilt_derivative`, `tilt_bound`, `differentiate_tilt` |
| [Transport](ChargeCalibration/Transport.lean) | 6 | `loss_gt`, `loss_pos`, `ratio_pos`, `initial_cost_pos`, `late_cost`, `cumulative_size` |
| [WickCurrent](ChargeCalibration/WickCurrent.lean) | 4 | `gamma_charge`, `mix_charge`, `wick_current_eq`, `wick_current_entry` |
| [WickPair](ChargeCalibration/WickPair.lean) | 3 | `spin_determinant`, `paired_det`, `wick_radial` |
| [Words](ChargeCalibration/Words.lean) | 4 | `read_error`, `scaled_sum`, `power_split`, `absorb` |

## Separate finite experiment

From the repository root, with NumPy available, run

```sh
python3 -I -B -W error n1/research/lattice_gap_charge_calibration_20261230/check_free.py
```

Exit 0. The [script](check_free.py) checks the four original probe
source hashes, evaluates the scalar Wick pairs and differentiates the
full current covariance by central differences at 25 points. The
scaled divergence error is the maximum entrywise error after multiplying
by $r^8/72$. It repeats the original letter, sign, free algebra and
nested surface tests with both matrix choices and matching inverses.
The test uses $\kappa=\kappa'=1$, so here $c_0=16\pi^4$.
This differs from the physical substitution $1/\pi^2$ for each of them
in `physical_constant`. Floating-point diagnostics do not certify an
estimate or an interacting limit.

```text
NumPy 2.5.3, finite free tests only
gamma4 gamma2: 25 scalar pairs and divergences, max scaled error 5.41464e-09
gamma4 gamma2: coefficients 19.7392088 -78.9568348, c0=1558.54546, nested relative error 0.00511085
chargeSpin: 25 scalar pairs and divergences, max scaled error 5.41464e-09
chargeSpin: coefficients 19.7392088 -78.9568348, c0=1558.54546, nested relative error 0.00511085
```

## Checks during development and boundaries

An early 22-module run checked only 84 roots. It predates the direct
Wick calculations and the stress and energy interface. In subsequent
per-module builds, plain numerical simplification left finite matrix
indices unresolved. The proof now enumerates the coordinate order and
proves the common change of dotted basis. A derivative conversion and
the normalization of the powers of $\pi$ needed explicit identities.
Warnings from unnecessary tactic sequencing were corrected. The receipt
above is from a fresh build of the whole final source set.

The checker does not validate the continuum derivation of the grouped
Wick sums or construct the interacting inputs of `SmallCells`.
See [free tests](free.md), [calibration](calibration.md) and
[the energy proof](energy.md) for those distinctions.
