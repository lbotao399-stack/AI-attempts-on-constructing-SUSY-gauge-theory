# Technical reviews of rough faces and elementary overlap insertions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap E07.1 and E10.1.
Li Botao, operator. OpenAI Codex GPT-6 /root records distinct
internal GPT-6 Luna AI reviews on 23 December 2026 UTC.
See [the two criterion decisions](overlap_edge_scope_dec23.md)
for the separate scientific scope review. These checks are
internal to Codex, without external refereeing or formal verification.

## 1. Gauge integral

* **/root/gauge_boxes_dec23** checked [free and small-field boxes](overlap_box_gauges_dec23.md)
  and [the covers of walls and the torus](overlap_cover_gauges_dec23.md)
  at **b6c79f3873b5ea9b918380862dc1beac4da3d02e**.
  Accepted with the stated lower scale thresholds and dyadic
  radii. The reviewer inspected the pinned text and Git tree.
* **/root/gauge_contours_dec23** examined [the shell](overlap_shell_filling_dec23.md)
  and [replacement on winding and dense components](overlap_energy_replacement_dec23.md)
  at **44dd4e0be22077389e1fef78fa37e472bf8b2494**.
  The geometric conclusion supplies a field-independent list
  of link sets. The replacement can change components of the
  admitted gauge space.
* **/root/gauge_measure_dec23** reviewed [the exponential estimate](overlap_exponential_collar_dec23.md)
  at **1fd0a6ca0b68c8df5166c93a4c55983ae533b95d**.
  The two-endpoint determinant comparison, Haar integral,
  induction over faces, pressure transfer and separate
  derivative bounds passed subject to geometric replacement (1).
  The simultaneous exponential estimate applies down to a
  sufficiently small power of the cutoff. Estimate (3) gives
  the single-face conclusion on the entire interval including
  zero. The high-moment statement (7) requires the mass restriction.

## 2. Elementary correlation functions

* At **3870194dddd507582549ade30c7dd578c327d2ff**,
  **/root/gauge_boxes_dec23** accepted [segments](overlap_edge_segments_dec23.md),
  [clovers](overlap_edge_clovers_dec23.md) and
  [placements](overlap_edge_placements_dec23.md).
  The conditional comparison needs localization, good staples
  and access only through a whole segment or its inverse.
  At fixed physical support the open-box concentration rate
  $V/d^8$ pays both errors on this sequence. Two-cycles
  reduce to coincident sites after the stated exclusions
  with these probe paths. The reviewer inspected the
  [elementary checker](check_overlap_edge_dec23.py) as finite
  controls, without running it.
* **/root/gauge_contours_dec23** reviewed [the moments](overlap_edge_forces_dec23.md)
  and [the ordered Hessian](overlap_edge_hessian_dec23.md)
  at **3870194dddd507582549ade30c7dd578c327d2ff**.
  No remaining objection to the stated estimates. The two
  backgrounds in (3) preserve the positive exponent. The
  linear and quadratic differences cost $a^{3/2}$ and $a^3$
  after assigning equation sites. With one force the
  extra powers or the projected-pair rotation give the required
  $b^{-2}$ bound up to a fixed power of $\beta$. Only isolated
  pairs on one edge contribute to the leading even moments.
  On a repeated bond each Wilson face contributes
  $\beta\operatorname{Tr}(U_p)/8$ in a unit direction.
* **/root/gauge_measure_dec23** accepted [the breaking](overlap_edge_defect_dec23.md),
  [pole](overlap_edge_pole_dec23.md) and [Ward variation](overlap_edge_ward_dec23.md)
  from **36115eb11ee70ace8cb3c4881092b9ce926638f1** with
  **d93d1073653c8cb668bd5f44cec7857498c9b955** and
  **d8af00e178ff07be2b326522a6066915b7a4c0b9**.
  The one-hit, no-free-row term requires two powers from
  placement or Taylor subtraction in the breaking. Two
  hits leave a paired slot, giving $b^4a^5$, and three give
  $g b^4a^4$ with a summable kernel. The review retained
  the negative mixed contact and every differentiated term.
  The reviewer queried the central test derivative. Checking
  the prefactor $a$ in the residue resolved that objection.
  The final text displays the finite contribution explicitly.
  The two momentum moments $1/4$ and $7/8$ give the stated
  strict bounds. This review used the pinned Git files and
  diffs without executing the programs.

## 3. Finite controls

On **d8af00e178ff07be2b326522a6066915b7a4c0b9** the author ran
from this directory with Python 3.14.3 and SymPy 1.14.0

~~~sh
python3 -I -B -W error check_overlap_energy_replacement_dec23.py
python3 -I -B -W error check_overlap_edge_dec23.py
python3 -I -B -W error ward20_check.py --output ../../../../ward20-replayed-verified-dec23.json
cmp ../../../../ward20-replayed-verified-dec23.json ward20_receipt.json
ruff check --no-cache check_overlap_edge_dec23.py check_overlap_energy_replacement_dec23.py
ruff format --check --no-cache check_overlap_edge_dec23.py check_overlap_energy_replacement_dec23.py
~~~

[Geometry and determinant controls](check_overlap_energy_replacement_dec23.py)
passed 257,603 assertions. The elementary checker passed 87,466.
The [original Ward receipt](ward20_receipt.json) matched byte for byte
with 375 checks and 832 exterior coefficient comparisons.
Both Ruff commands passed. The finite arithmetic cannot establish
uniformity of the gauge integral or of the limit in the joint
test norm. The work uses the [specified physical domain](overlap_edge_target_dec23.md)
throughout. In particular the two elementary results use the
same positive bare mass and denominator with $m/a\to\infty$.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
