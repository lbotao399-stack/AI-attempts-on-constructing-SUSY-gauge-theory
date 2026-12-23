# Review of the thermal Wilson source bounds and path limits

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana C14,
C18, B08.5, D01–D04, D10 and E10. Li Botao, operator.
OpenAI Codex GPT-6 /root, author and recorder, 23 December 2026 UTC.
Input main **e33239fdb4ee7047e5822ec146d0c60072a9b62f**.
All reviewers below were distinct internal Codex GPT-6 Luna
sessions. These are AI reviews. No human refereeing or formal
proof verification is claimed.

## 1. Technical decisions

* /root/wilson_turns_tech23 identified an ambiguous prefix
  in [planar continuation](wilson_thermal_rows_paths_dec23.md)
  at **8e81efad95f68b96f27d69effc8328a9eac9b82b**. Using the
  full carrier prefix could cross $x$ slices. At
  **33245280cdcf981ca7021e83eaf15924e821d547** the proof
  explicitly cuts at both ends and starts the planar prefix
  at the identity. The reviewer accepted the repaired result
  subject to the cited two-half estimates. The two end indices
  cost at most nine. [The series](wilson_thermal_rows_series_dec23.md)
  was repinned to that proof at
  **45f6d24e16347f03e21ece6a2e8c2ed77ded0076** and
  [the contact comparison](wilson_thermal_rows_frames_dec23.md)
  to that series at **c389de39f2102c5daf370dd53e8566b8b2c6edda**.
* /root/wilson_frames_tech23 accepted the series and frame
  arguments at **8e6c8656f8bdbb6e431647d27528e0be04d1cc82**
  against the indicated path estimates, and checked the updated
  pins and [both volume orders](wilson_thermal_rows_limits_dec23.md)
  at **606c5497e12ba8ef68ae8f32396d9de65cd0ac22**. The review
  covered two-cycles, the longer-cycle exponent, the separate
  $k!p!$ denominator, signed contacts, exceptional positions
  and shared gauge variables. It confirmed weak star extraction
  with the Fourier tail bound, the bounded slab transfer and
  the counterexample to arbitrary full-sequence convergence.
  The earlier transfer and parity theorems remain cited inputs.

## 2. Scientific scope

/root/wilson_thermal_scope23 objected to general identification
of all mixed integrals at **1992afa0f65b356d95bc6475d17f11bec71c8f60**.
The [target](wilson_thermal_rows_target_dec23.md) now distinguishes
the statements. The limit note proves compactness on a common
subsequence for arbitrary monotone choices and gives a switching
counterexample. The explicit full-sequence formula uses the
three stated fixed path types. The reviewer accepted the
bounded research contribution at
**606c5497e12ba8ef68ae8f32396d9de65cd0ac22** on reassessment.

The signed argument uses the full mass cap on sufficiently
long cylinders and a separate spin comparison on cubes.
It does not settle B08.5 or critical matching, C14 for the
unrestricted physical sources, C18 through the ultraviolet
induction, the full D01–D04 or D10 hierarchy or E10 with
arbitrary renormalized composites. D02.1 already has credit.
There is no change of grade under map 1.10.0. The zero
separated limit of these elementary rows cannot witness D05.
A next test is the joint behavior of a genuinely propagating
singlet with its mixed contacts in the critical interval.

## 3. Finite checks

From this directory with Python 3.14.3, the author ran
each command below. The new check is at
**1992afa0f65b356d95bc6475d17f11bec71c8f60**, the older
scripts are from the input main. The scope reviewer also
ran the new check.

| Command | Passing assertions |
|---|---:|
| [python3 -I -B check_wilson_thermal_rows_dec23.py](check_wilson_thermal_rows_dec23.py) | 42,050 |
| [python3 -I -B check_wilson_holonomy_halves_dec20.py](check_wilson_holonomy_halves_dec20.py) | 6,191 |
| [python3 -I -B check_wilson_cell_dec22.py](check_wilson_cell_dec22.py) | 1,249,578 |
| [python3 -I -B check_wilson_cylinder_dec22.py](check_wilson_cylinder_dec22.py) | 131,857 |
| [python3 -I -B check_wilson_magnetic_time_dec23.py](check_wilson_magnetic_time_dec23.py) | 115,511 |

The new script tests the cut prefix with a noncommuting
earlier matrix, detects the wrong initialization, checks
finite Fourier and placement counts, signs by the full
Pfaffian recursion and connector use on nested grids.
It cannot certify any ensemble estimate or limit.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
