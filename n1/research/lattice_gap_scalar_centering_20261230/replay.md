# Author verification on 30 December 2026 UTC

Operator `chidafenxiaogui-alt`. AI system OpenAI Codex (GPT-6).
Source [2e325b417dc0ca6f56edf94f385a1dd475cb23a4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2e325b417dc0ca6f56edf94f385a1dd475cb23a4).
This is the author's build. Independent scientific review is requested on the PR head.

## Package and commands

I ran the two Python commands below from a separate checkout of the
pinned [XuGap package](../mass_gap_formal_20261227). The first two shell
lines give the corresponding in-tree paths from a repository root.
Use the dependencies at the manifest revisions with Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b` built.

```sh
packet="$PWD/n1/research/lattice_gap_scalar_centering_20261230"
cd n1/research/mass_gap_formal_20261227
python3 -I -B -W error "$packet/verify.py" --sources-only
nice -n 10 python3 -I -B -W error "$packet/verify.py" --jobs 3
```

Both exited 0. The first validates the local roster and the hashes of
`lean-toolchain`, `lakefile.toml` and `lake-manifest.json`. The second
checks the package revisions, builds all modules below from source in a
fresh directory, compiles a generated `Joint.lean` importing them together
and repeats the axiom audit. Each module including `Joint` ran with
`lean -j1 --trust=0 -DwarningAsError=true -o NAME.olean NAME.lean`.
Each exited 0. The checker relies on the installed compiler and pinned
libraries for elaboration.

```text
source closure 37 local modules, 141 roots
Lean (version 4.19.0, arm64-apple-darwin23.6.0, commit 6caaee842e94, Release)
 38 exit 0 Joint
PASS individual and joint 141
kernel input 141 roots, 24201 constants
kernel accepted 141 roots, axioms #[propext, Classical.choice, Quot.sound]
```

[verify.py](verify.py) uses the original loader and kernel replay routines
from [Replay.lean](../gap_of_theory_20261227/Replay.lean) up to `def main`.
The required SHA-256 is
`3308f5939df3add0b4bc408e6719f9056d9385948560408fb86aaa7d5a433ad9`.
[The local driver](ReplayDriver.lean.in) selects the declarations below,
checks their module origin and theorem kind, rejects unsafe, partial
and native evaluation paths, and submits the transitive closure to an
empty kernel. This uses the same approach as #2119 and #2131.
No GoT or lattice DAG result is imported by the proofs.

## Individual and joint axiom reports

All 141 names below carry the prefix `ScalarCentering.`.
For **each name** the individual and the joint `#print axioms` reports
have exactly the set `[propext, Classical.choice, Quot.sound]`.
The 141 normalized sorted-set lines emitted by the checker, selected
with `grep '^ScalarCentering\.'` including final LF, have SHA-256
`dda5e4290cd0ca362a8716fcc6007473d2bdbbfa796025d4ac44ed6300e6c6f8`.

| Module | Count | Theorems |
|---|---:|---|
| [Blocks](ScalarCentering/Blocks.lean) | 3 | `sample_sum`, `one_block`, `modes_period` |
| [Bounds](ScalarCentering/Bounds.lean) | 3 | `supported_sum`, `grid_bound`, `grid_osc` |
| [Center](ScalarCentering/Center.lean) | 4 | `exact_center`, `center_period`, `center_sup`, `center_lip` |
| [Children](ScalarCentering/Children.lean) | 6 | `child_mesh`, `child_count`, `child_distance`, `probe_norm`, `probe_constant`, `child_identity` |
| [Coefficients](ScalarCentering/Coefficients.lean) | 4 | `read_coefficients`, `child_factor`, `embed_site`, `stencil_read` |
| [Counterprofile](ScalarCentering/Counterprofile.lean) | 6 | `side_pos`, `torus_support`, `third_cost_nonneg`, `other_axis`, `admissible_modes`, `modes_sup` |
| [Covariance](ScalarCentering/Covariance.lean) | 3 | `original_action`, `mean_action`, `mark_action` |
| [Derivatives](ScalarCentering/Derivatives.lean) | 2 | `harmonic_next`, `harmonic_period` |
| [Endpoint](ScalarCentering/Endpoint.lean) | 2 | `charge_value`, `endpoint_sum` |
| [Envelope](ScalarCentering/Envelope.lean) | 4 | `increase_variation`, `box_weight`, `five_envelope`, `holder_envelope` |
| [EvenExample](ScalarCentering/EvenExample.lean) | 4 | `reflect_zero`, `reflected_child`, `stencil_symmetry`, `example_even` |
| [Geometry](ScalarCentering/Geometry.lean) | 6 | `ratio_gt`, `ratio_pos`, `spacing`, `side_at`, `same_cutoff`, `mesh_ratio` |
| [HolderEstimate](ScalarCentering/HolderEstimate.lean) | 3 | `amplitude_bound`, `increment_bound`, `third_modulus` |
| [Jet](ScalarCentering/Jet.lean) | 3 | `jet_slope`, `jet_difference`, `five_derivatives` |
| [Level](ScalarCentering/Level.lean) | 3 | `tail_level`, `total_bound`, `head_level` |
| [Marks](ScalarCentering/Marks.lean) | 3 | `common_mean`, `vacuum_cancels`, `mark_split` |
| [Mirror](ScalarCentering/Mirror.lean) | 5 | `residue_value`, `reflect_twice`, `cell_val`, `cell_mirror`, `link_alignment` |
| [Obstruction](ScalarCentering/Obstruction.lean) | 5 | `example_read`, `example_priced`, `example_mean`, `example_charge`, `sharp_marks` |
| [Oscillation](ScalarCentering/Oscillation.lean) | 4 | `line_lipschitz`, `oscillation_from_derivative`, `periodic_derivative`, `bounded_periodic_difference` |
| [Packet](ScalarCentering/Packet.lean) | 4 | `root_smul`, `scaled_root`, `root_constant`, `packet_cost` |
| [Phases](ScalarCentering/Phases.lean) | 3 | `phase_slope`, `sine_period`, `sine_slope` |
| [Profiles](ScalarCentering/Profiles.lean) | 4 | `period_line`, `derivative_line`, `smooth_grid`, `modulus_grid` |
| [Pullback](ScalarCentering/Pullback.lean) | 5 | `period_multiple`, `period_grid_shift`, `periodic_raw`, `allocated_read`, `allocated_price` |
| [Rate](ScalarCentering/Rate.lean) | 3 | `price_identity`, `price_bound`, `geometric_tail` |
| [Residues](ScalarCentering/Residues.lean) | 6 | `tiles_site`, `tiles_sum`, `grid_card`, `mean_const`, `mean_sub`, `mean_bound` |
| [Scalar](ScalarCentering/Scalar.lean) | 3 | `root_raw`, `root_mean`, `scalar_identity` |
| [Scales](ScalarCentering/Scales.lean) | 7 | `pace_pos`, `pace_mul`, `mesh_formula`, `mesh_hierarchy`, `mesh_power`, `price_nonneg`, `cost_exponent` |
| [Selector](ScalarCentering/Selector.lean) | 4 | `sample_total`, `surviving_mode`, `canceled_mode`, `select_mode` |
| [Sharpness](ScalarCentering/Sharpness.lean) | 1 | `endpoint_obstruction` |
| [SmallCell](ScalarCentering/SmallCell.lean) | 3 | `smooth_marks`, `holder_marks`, `full_subtraction` |
| [Space](ScalarCentering/Space.lean) | 2 | `split_displacement`, `four_axes` |
| [Split](ScalarCentering/Split.lean) | 4 | `split_scale`, `ratio_window`, `low_modes`, `two_bounds` |
| [Support](ScalarCentering/Support.lean) | 3 | `product_measure`, `local_sites`, `local_union` |
| [Torus](ScalarCentering/Torus.lean) | 5 | `step_add`, `torus_line`, `site_shift`, `grid_period`, `grid_derivative` |
| [Uniform](ScalarCentering/Uniform.lean) | 3 | `coarse_sum`, `fine_sum`, `uniform_difference` |
| [Wave](ScalarCentering/Wave.lean) | 5 | `wave_period`, `third_turn`, `wave_box`, `third_spacing`, `wave_sample` |
| [Window](ScalarCentering/Window.lean) | 3 | `winding`, `hits_mem`, `hits_measure` |

## Scope and development

Early module runs exposed a missing cast in modular reindexing, mismatched
orders of scalar factors, missing explicit positivity witnesses, a missing
profile import and redundant binders under strict warnings. These were
corrected before the clean build above. The earlier 89-root preflight
also passed, and covered only the upper-bound and covariance part.

The verified scope is the finite-cutoff comparison with the named
hypotheses and the finite counterexample family on the fixed torus.
The fixed infinite series, localization by a smooth partition and application
to the physical notes are [written arguments](endpoint.md).
No physical leaf or independent review is inferred from replay.
