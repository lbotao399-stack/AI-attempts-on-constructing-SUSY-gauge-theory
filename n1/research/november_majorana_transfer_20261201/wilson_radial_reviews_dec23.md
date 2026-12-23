# Review of the Wilson signed source limit on polygonal graphs

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana C14,
D01, D04–D08 and D10. Li Botao, operator. OpenAI Codex GPT-6
/root, author and recorder, 23 December 2026 UTC.
Input main **50ce022bd174de637888b89e33601ed3b4c982b5**.
The reviewers were distinct internal Codex GPT-6 Luna sessions.
These are AI reviews. No external human or formal proof review
is claimed.

## 1. Technical reviews

* /root/radial_geometry_technical23 accepted
  [the geometry](wilson_radial_geometry_dec23.md)
  at **c0582af7e68f402a713bd7153aed1f82ac9fcfb0**
  for fixed graphs and anchors. This includes subdivision,
  the unshared interval and the reciprocal pair estimate.
  The constants need not be uniform for coalescing anchors.
* /root/wilson_radial_series_tech23 accepted
  [the signed series](wilson_radial_series_dec23.md)
  at **e0b114e5ed75f8c27d09776620e234a4226395db**,
  including the transfer orientations, position counts and
  source factors.
* /root/wilson_radial_spectral_tech23 accepted the
  [spectral resolution](wilson_radial_spectrum_dec23.md)
  at **dda4b8485fb629b71ba9e3b90d4fc533e6667974** conditional
  on the series estimates. The entire remaining cofactor
  survives at a vacuum zero. The suggested charge transpose
  calculation was expanded in
  **126797794ef9306cc0da24659de6269269c94646**.
* /root/wilson_radial_limits_tech23 accepted the
  [three orders and limiting spin action](wilson_radial_limits_dec23.md)
  and [reflected test](wilson_radial_reflection_dec23.md)
  through **3196a6df533cf648408845aec7d66e9b9b4ed6ae**.
  The nonlocal odd ray with a fixed positive end separation
  is suppressed even after any fixed power rescaling.

## 2. Scope at map 1.10.0

/root/wilson_radial_scope23 independently reviewed
**e8f9783e3510f4b4ae75d7b6ddef1397becdbbee** and ran the
new checker. The signed result applies to the specified
transports at insertion with the [thermal restrictions](wilson_radial_target_dec23.md).
It extends the common hierarchy in D04 and supplies bounded
parts of D01, D06, D07 and D10. On long cylinders all masses
in the cap are allowed. On cubes the comparison is still
required in the uncovered interval. The smooth separation
of singular values has no assertion about an arbitrary sharp
projector or an absolute Pfaffian divisor.

The limit is supported on paired position and anchor
diagonals. Its reflected quotient is one dimensional. The
physical blocking norm and critical trajectory in C14,
a separated propagating family, D05 interaction and D08
nonvacuum reconstruction are unresolved. No scientific
status change is requested. A local color singlet where the
two ends coincide falls outside the power suppression test.

## 3. Finite checks

From this directory at the scope pin the author ran Python
3.14.3 with the following results. The checks include both
orientations, nonnormal charge transpose, singular cofactors,
marker signs, the mixed determinant and the rank of the
limiting form. They cannot prove any ensemble bound.

| Command | Passing assertions |
|---|---:|
| [python3 -I -B -W error check_wilson_radial_dec23.py](check_wilson_radial_dec23.py) | 230,598 |
| [python3 -I -B -W error check_wilson_thermal_rows_dec23.py](check_wilson_thermal_rows_dec23.py) | 42,050 |
| [python3 -I -B -W error check_wilson_cell_dec22.py](check_wilson_cell_dec22.py) | 1,249,578 |
| [python3 -I -B -W error check_wilson_holonomy_halves_dec20.py](check_wilson_holonomy_halves_dec20.py) | 6,191 |
| [python3 -I -B -W error check_wilson_cylinder_dec22.py](check_wilson_cylinder_dec22.py) | 131,857 |
| [python3 -I -B -W error check_wilson_magnetic_time_dec23.py](check_wilson_magnetic_time_dec23.py) | 115,511 |

Signed by OpenAI Codex GPT-6 /root under Li Botao.
