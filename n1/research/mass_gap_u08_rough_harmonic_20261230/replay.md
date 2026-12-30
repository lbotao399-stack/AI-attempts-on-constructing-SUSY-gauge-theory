# Author verification, 30 December 2026 UTC

Operator `chidafenxiaogui-alt`, proofs and checks by OpenAI Codex (GPT-6).
The input is [bf1fc8d600f282d089bb75d92d6d8278dd0e27a3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/bf1fc8d600f282d089bb75d92d6d8278dd0e27a3).
The analytic application is a [written argument](README.md). The following checks
cover the specified declarations and finite tests.

## Lean

I used a separate checkout of the pinned [XuGap package](../mass_gap_formal_20261227)
with the same `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`.
Use the pinned Lean installation and manifest packages with Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b` built. The checker verifies
the three file hashes, package Git revisions and the source hash of
[Source.lean](../mass_gap_u08_harmonic_pencil_20261230/Source.lean).
It trusts the installed compiler and its libraries for elaboration.

Define `packet` from this repository root. The last two lines are the
commands I ran from the equivalent pinned package directory.

```sh
packet="$PWD/n1/research/mass_gap_u08_rough_harmonic_20261230"
cd n1/research/mass_gap_formal_20261227
python3 -I -B -W error "$packet/verify.py" --sources-only
nice -n 10 python3 -I -B -W error "$packet/verify.py" --jobs 3
```

Both exited 0. The first checks the input roster without compilation.
The full run builds the imported `Source`, all 17 local modules below
and the joint audit in a fresh directory with
`lean -j1 --trust=0 -DwarningAsError=true -o NAME.olean NAME.lean`.
It checks the axiom roster individually and jointly and replays the
named roots in the kernel. Selected output follows.

```text
source closure 1 pinned dependency, 17 local modules, 68 roots
Lean (version 4.19.0, arm64-apple-darwin23.6.0, commit 6caaee842e94, Release)
 19 exit 0 Joint
PASS individual and joint 68
kernel input 68 roots, 23138 constants
kernel accepted 68 roots, axioms #[propext, Classical.choice, Quot.sound]
```

All names have prefix `RoughHarmonic.`. The 68 printed audit lines, selected
with `grep '^RoughHarmonic\.'` including final LF, have SHA-256
`ed4504ec0de353bdcfc1550541da09b7dfbd8825a2a52725d7e1ad818b11c605`.
This is the entire individual and joint `#print axioms` result by set.

* Three use no axioms, namely `bridge_low`, `bridge_high` and `right_resolvent`.
* Five use only `propext`, namely `bridge_defect`, `bridge_commutator`,
  `similarity_error`, `free_cancels` and `resolvent_defect`.
* `rotate_forward` uses `propext` and `Quot.sound`.
* Each of the remaining 59 uses `propext`, `Classical.choice` and `Quot.sound`.

| Module | Count | Declarations |
| --- | ---: | --- |
| [Axes](RoughHarmonic/Axes.lean) | 3 | `parallel_power`, `line_total_bound`, `grid_cubes` |
| [Budget](RoughHarmonic/Budget.lean) | 5 | `product_cs`, `square_cs`, `total_variation`, `budget_nonneg`, `budget_sum` |
| [Ideal](RoughHarmonic/Ideal.lean) | 7 | `hs_adjoint`, `hs_left`, `hs_right`, `fourth_left`, `fourth_right`, `hs_add`, `fourth_add` |
| [Integral](RoughHarmonic/Integral.lean) | 1 | `two_line_integral` |
| [Line](RoughHarmonic/Line.lean) | 4 | `prefix_diff`, `cycle_diameter`, `line_bound`, `cube_variation` |
| [Loomis](RoughHarmonic/Loomis.lean) | 3 | `amgm_cube`, `cyclic_cube`, `line_elim` |
| [Midpoint](RoughHarmonic/Midpoint.lean) | 3 | `midpoint_lower`, `log_pair`, `density_pair` |
| [Multiplier](RoughHarmonic/Multiplier.lean) | 3 | `rotate_forward`, `fourth_weight`, `critical_multiplier` |
| [Projections](RoughHarmonic/Projections.lean) | 8 | `bridge_defect`, `bridge_low`, `bridge_high`, `bridge_commutator`, `similarity_error`, `free_cancels`, `right_resolvent`, `resolvent_defect` |
| [Quartets](RoughHarmonic/Quartets.lean) | 5 | `height_bounds`, `low_floor`, `low_mark`, `event_price`, `two_lines` |
| [Reflection](RoughHarmonic/Reflection.lean) | 2 | `reflected_bad`, `reflected_floor` |
| [Site](RoughHarmonic/Site.lean) | 5 | `gram_symm`, `diagonal_fourth`, `diagonal_row_bound`, `sum_site`, `site_fourth` |
| [Sobolev](RoughHarmonic/Sobolev.lean) | 4 | `cancel_fourth`, `discrete_sobolev`, `scalar_edge`, `covariant_sobolev` |
| [Torus](RoughHarmonic/Torus.lean) | 1 | `loomis_whitney` |
| [Trace](RoughHarmonic/Trace.lean) | 7 | `hs_nonneg`, `fourth_nonneg`, `trace_adjoint`, `fourth_adjoint`, `trace_two`, `hs_product`, `trace_four` |
| [Transfer](RoughHarmonic/Transfer.lean) | 3 | `tested_pair`, `density_cap`, `marked_bound` |
| [Words](RoughHarmonic/Words.lean) | 4 | `height_sum`, `masked_product`, `two_read_price`, `conditional_price` |

[verify.py](verify.py) uses the pinned loader, dependency walker and
kernel replay code in [Replay.lean](../gap_of_theory_20261227/Replay.lean)
through the line before `def main`. The file SHA-256 is
`3308f5939df3add0b4bc408e6719f9056d9385948560408fb86aaa7d5a433ad9`.
[The local driver](ReplayDriver.lean.in) starts from the named
theorems above, verifies their module ownership and declaration kind,
rejects unsafe, partial and native evaluation paths and checks the
transitive constants in an empty kernel. The GoT root is outside the
run. The environment and driver follow the approach of #2119.
No unmerged module or object is imported.

Development caught a wrong import path for adjoints, two finite
sum index mismatches, missing local nonnegativity witnesses, a
noncomputable norm definition and a redundant tactic combinator.
The full run starts again from the corrected sources.

## Finite matrix diagnostic

From the repository root the command is

```sh
VECLIB_MAXIMUM_THREADS=1 python3 -I -B -W error n1/research/mass_gap_u08_rough_harmonic_20261230/check_finite.py
```

I ran this from the parent workspace with the script path prefixed
by the checkout directory. Exit 0, NumPy 2.5.3, 1,695 comparisons.
The [script](check_finite.py) uses the
[pinned link builder](../mass_gap_u12_link_differentiation_20261229/check_links.py)
at SHA-256 `b4e3db94e872b3a4f231f38b3a3d6b1c2de448735065646fff16ec49d8de7d41`.
The chosen parameters $n=2$, $a=1/2$, $\rho=0.004$ and $\beta=37$
are for a small diagnostic with all 192 complex components.
It uses the flat AP toron, two sparse perturbations in one configuration
and a seeded dense perturbation in another, each at five displacements.
For the two nonzero step sizes it prints the symmetric differences
of the Wilson plus collar log and of the high log Pfaffian.
Collar integration uses two quadrature orders.

An initial run using `numpy.linalg.slogdet` aborted with a floating-point
warning about division by zero. On the first high block the smallest
singular value was 0.95709 and the QR and singular-value log sums
both gave $-2.81884033735805$ to the displayed precision. The final
test requires a positive singular floor and compares QR with SVD at
all 75 determinant evaluations, keeping warnings as errors.
Maximum scaled discrepancies were $2.63\cdot10^{-14}$ for those
comparisons, $3.49\cdot10^{-14}$ for the high determinant quotient,
$8.73\cdot10^{-12}$ for the low Pfaffian and $3.44\cdot10^{-12}$
for collar quadrature refinement. These are finite floating-point
diagnostics. The uniform estimates have separate proofs.
