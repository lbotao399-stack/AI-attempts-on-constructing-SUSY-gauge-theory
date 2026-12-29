# Actual positive history and sharp opposite-Weyl windows

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205` on `adjoint_overlap`. D01.2, U08 and U09.
Li Botao, operator. OpenAI Codex GPT-6 `/root`, author, 29 December 2026 UTC.
[Input main](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/c1a25f45a8171aa6b684b414a522be67e27e27d5).
The initial [Map 1.40](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/4f1e0a9942dfad5a1d19be55a3e58a076a69f916)
input was extended to include the
[actual residual stage](../../mass_gap_u1_post_map140_actual_sources_20261229/XuGap/ActualU1ResidualStageDec30.lean)
from [#1641](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1641).

## Result

For the original ordered Majorana word on the positive sea, [the finite proof](finite.md)
identifies one probability integral of the sum over **all** pairings and
independent true spectral heights. Arbitrary joint cuts on this sum
admit a total-variation **error** bound before gauge averaging. It uses
a second moment of each changed row and counting norms of the other rows.
For opposite chiralities the proof also gives an absolute estimate
on inner windows including the kernel.

The [physical application](physical.md) imports the specified conditional
row estimates of [#1611](../../mass_gap_d01_vanishing_sea_mass_20261229/start.md)
on the [common residual trajectory](../../mass_gap_d01_common_residual_trajectory_20261229/limits.md)
of #1628. It keeps the actual low limit, every incident contact and
the mass-dependent Taylor rule. It does not identify a sharp filtered
calculation at exactly zero bare mass with the positive one.

[Window estimates](windows.md) extend the measured source bound of
[#1630](../PositiveRadius/heights.md) at the original total radii.
Arbitrarily many marked ordinary rows are allowed on the stated
spectral supports, alongside a growing number of unrestricted marks.
The unmarked remainder stays uncut. This estimate is analytic.

[The sharper bound](envelope.md) uses the individual changes at the
original positions, including zero allowances for unchanged rows.
The same exceptional set works for all spectral cells, joint masks
and allowed choices of the centered part and unit. Under the
specified polynomial primitive row bounds, §4 also permits a
growing number of pairs.

| Lean source | Checked conclusion |
|---|---|
| [SeaHistory](SeaHistory.lean), [SeaStage](SeaStage.lean) | Real positive partition, normalized empty word, actual history probability, integrable spectral representation, undivided zero reference |
| [SeaPairs](SeaPairs.lean), [SeaRecursion](SeaRecursion.lean), [SeaContact](SeaContact.lean) | Ordered pairing signs, one vacuum, odd and repeated slots, physical equation on every incident row, integrated fourth power of the spacing |
| [SeaSpectrum](SeaSpectrum.lean), [SeaEndpoints](SeaEndpoints.lean) | All distinct original heights, massive energy, commutation through inverse and inverse charge, unequal endpoints give zero |
| [SeaNorm](SeaNorm.lean), [SeaEnergy](SeaEnergy.lean), [SeaCentered](SeaCentered.lean) | Counting norm, sharp Parseval, positive centered reading, exact conversion to the raw inverse |
| [SeaVariation](SeaVariation.lean), [SeaSharp](SeaSharp.lean) | Measure integral of arbitrary joint cell variation, signed contact assembly, recovery on removing all cuts |
| [SeaTickets](SeaTickets.lean), [SeaBound](SeaBound.lean) | `from_rows` for each even degree, with no joint moment assumption |
| [SeaWindow](SeaWindow.lean), [SeaOpposite](SeaOpposite.lean), [SeaMoment](SeaMoment.lean) | `opposite_window` and `integrated_opposite`, including zero and true multiplicities |
| [SeaLimit](SeaLimit.lean) | Bounded observations, varying spaces, low limit from uncut convergence and separate high and comparison estimates |
| [SeaTelescoping](SeaTelescoping.lean), [SeaIncidence](SeaIncidence.lean) | One changed line, each original position used once |
| [SeaPhysical](SeaPhysical.lean), [SeaFlags](SeaFlags.lean) | Original physical centered and unit entries, mixed flags with one common bound |
| [SeaEnvelope](SeaEnvelope.lean), [SeaChoice](SeaChoice.lean) | Integrable bound before choosing the flags or cells, one common exceptional set, and integration of a measurable final reading |

## Replay

From this directory with the repository history and the pinned
Lean 4.19.0 Mathlib packages of the XuGap project available, run

```sh
python3 -I -B -W error check_exact.py
python3 -I -B -W error check_windows.py
python3 -I -B -W error check_envelope.py
python3 -I -B -W error verify.py --sources-only
python3 -I -B -W error verify.py --project ../../mass_gap_formal_20261227
```

The last command also accepts another checkout of that project with
the identical manifest and package revisions. It uses a temporary
directory and no installed research objects. Missing imported Mathlib
objects are built there from the pinned sources. The 115 U01/U02 modules
use the [existing checker](../../mass_gap_u02_finite_measure_20261228/verify.py).
The additional input modules and 19 written or machine-readable sources
must match the named input tree. The 24 new modules have 133 theorem
reports. Each individual and combined `#print axioms` report is
checked against the declaration inventory, allowing only `propext`,
`Classical.choice` and `Quot.sound`.

The 2,447 rational checks in [check_exact.py](check_exact.py) use
finite normal Ginsparg–Wilson blocks with the specified charges.
They separately expand the exterior polynomial, including a zero
vacuum with a nonzero saturated word. These examples are algebra tests.
The SU(2) gauge integration is in the Lean statements.
The 79,053 checks in [check_windows.py](check_windows.py) include
historical sources, stopped pairing counts and signs, projected
entries, window prices and the exponent split. The 44,754 checks of
[check_envelope.py](check_envelope.py) test all four physical
pair choices, sparse changes, the exact telescope, common
exception sets and a kernel case attaining the one-line factor.

## Scope

The [earlier U09 review](../../mass_gap_d01_global_observer_joint_low_review_dec29/U07-U09-frozen-scope-hold-half-global-observer-and-joint-low-dec28.md)
requires internal low subdivisions before gauge integration.
`from_rows` addresses that operation on the actual positive law.
The named source estimates, the Borel realization of the selected
auxiliary kernels and cuts, the physical operator expansion, and their
common cutoff and period construction remain analytic inputs to the
formal application. No proof of a kinetic gap on the full unobserved
space, unconditional U1 theorem or grade change is asserted.
