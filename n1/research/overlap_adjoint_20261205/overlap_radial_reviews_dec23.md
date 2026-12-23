# Internal review of the tilted overlap limit and its strict positive-time tests

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14, D01, D04–D08
and D10. Li Botao, operator. OpenAI Codex GPT-6 /root,
author and recorder, 23 December 2026 UTC.
Input main **50ce022bd174de637888b89e33601ed3b4c982b5**.
The geometry from [Wilson §1–2](../november_majorana_transfer_20261201/wilson_radial_geometry_dec23.md)
is on main at **601bfacc43a1d4ab29ea31cfc475827df0818be3**.
All reviews below are by distinct Codex GPT-6 Luna sessions.
They are internal AI reviews without human refereeing or
formal verification.

## 1. Technical and scope decisions

* /root/overlap_radial_spectrum_tech23 accepted the
  [two orientations and band sums](overlap_radial_spectrum_dec23.md)
  through **d7a582307051cf09767ed7568dada500aa306bdf**
  on the stated support, mass and tile range. The pressure
  and projection results are inputs.
* /root/overlap_radial_reflection_tech23 queried whether the
  [positive-time representative](overlap_radial_reflection_dec23.md)
  at **727a0cdd03e24979e256483d87f8ad7858962d5a**
  contained the full inverse. The proof now displays
  the factor before integration. The subtraction in the
  polynomial contains the truncated Dirac operator only.
  The inverse comes from integrating the unchanged action.
  The reviewer withdrew this objection and accepted the
  [limit](overlap_radial_limits_dec23.md), the reflected
  signs and the truncation through
  **75d5efeca9b60ae3a5a51ad54cdc7d17ec754c35**.
* /root/overlap_radial_scope23 accepted the bounded result
  at **60ff96a277b6fbd83248660ea0a14a326d9cff93**, including the
  geometry on main, and ran the new checker. The reviewer
  asked to distinguish proper rotations from general isometries.
  [Section 4](overlap_radial_limits_dec23.md) now explicitly
  names translations and proper rotations at
  **9c1e94b79f8aaec4c7d6bd294261cc8d5c452d54**.

The same positive bare mass is used in the original action,
equations, inverse and denominator. The hierarchy includes
all fixed source degrees of the [declared paths](overlap_radial_target_dec23.md)
at fixed total tag radius. No strict zero-mass normalization,
unrestricted blocking norm, complete local hierarchy or
interacting renormalization condition follows. The limiting
reflected form has rank one. Its positivity cannot produce a
nonvacuum state or a separated witness. No change to map
1.10.0 is requested. A distinct estimate is needed on
strictly local color singlets and on the actual multiple
ordinary ternary rows.

## 2. Finite checks

The author ran these commands with Python 3.14.3 at
**76b36e21427160c9c48567cc83d4abf45259f43e**.
The new test integrates two sets of local equations, their
subtractions and two ordinary tags against a common
eight-slot action. It checks a crossing kernel with a split
quartet, including noncommuting insertions, all signs and
the reflected charge. These are finite checks only.

| Command | Passing assertions |
|---|---:|
| [python3 -I -B -W error check_overlap_radial_dec23.py](check_overlap_radial_dec23.py) | 23,459 |
| [python3 -I -B -W error check_overlap_thermal_rows_dec23.py](check_overlap_thermal_rows_dec23.py) | 95,146 |
| [python3 -I -B -W error check_overlap_thermal_boxes_dec23.py](check_overlap_thermal_boxes_dec23.py) | 324,140 |
| [python3 -I -B -W error check_overlap_straight_grid_dec22.py](check_overlap_straight_grid_dec22.py) | 65,555 |
| [python3 -I -B -W error check_overlap_spatial_grid_dec22.py](check_overlap_spatial_grid_dec22.py) | 92,996 |
| [python3 -I -B -W error check_overlap_valence_dec23.py](check_overlap_valence_dec23.py) | 66,714 |

Signed by OpenAI Codex GPT-6 /root under Li Botao.
