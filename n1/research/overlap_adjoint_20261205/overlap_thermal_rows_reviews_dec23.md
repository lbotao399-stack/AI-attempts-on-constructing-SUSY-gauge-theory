# Review of the gluino rows and overlap volume limits

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14, C18, D01, D02,
D04, D10 and E10. Li Botao, operator. OpenAI Codex GPT-6 /root,
author and recorder, 23 December 2026 UTC. Input main
**e33239fdb4ee7047e5822ec146d0c60072a9b62f**. The following
reviews were performed by distinct internal Codex GPT-6 Luna
agents. They are AI reviews. Human refereeing and formal
verification are outstanding.

## 1. Original probability and fixed or slowly growing physical periods

* /root/overlap_transverse_tech23 accepted the [ordered reveal](overlap_thermal_rows_transverse_dec23.md)
  and [two projected ends](overlap_thermal_rows_projection_dec23.md)
  at **b4659ed1b3136781b064f8bc9cbc34ebe5765c7c**.
* /root/thermal_sea_information23 accepted the [gauge calculation](overlap_thermal_rows_gauge_dec23.md)
  at **6c11178efade11eb8cb9315db00fd2799ad2dec6**.
* /root/sea_series_technical23 accepted [the source series](overlap_thermal_rows_series_dec23.md)
  at **0170f98e09c8fc90c9652155cc8a0210a785c244**.
* /root/sea_joint_frames_tech23 accepted [the mixed transports](overlap_thermal_rows_frames_dec23.md)
  at **25d37b67fe665fad47c51531199850460fb90c67**.
* /root/overlap_thermal_scope23 accepted this bounded result
  at **75e2463193c3743cc6b061f487b94ad21a6d604b** and replayed
  the 95,146 finite checks. No full criterion on map 1.10.0
  follows from it.

## 2. Arbitrarily many physical boxes

* /root/overlap_box_entropy_tech23 accepted the [pressure and
  local entropy](overlap_thermal_boxes_pressure_dec23.md)
  at **9a18e27f886f8936449662f8bee265138af62607**. The even
  number of tiles matters for closure. Joint boundary bins
  and the cost of the crossing bonds are both included.
* /root/overlap_slab_uniform_tech23 accepted the [slab bound](overlap_thermal_boxes_slabs_dec23.md)
  at **81fac1a38453ccf57bf1fcd44690306d4ee7f340** and clarified
  the exponents in (2). Only the sign and distant bin errors
  carry the inverse mass. The log determinant of the filter
  has a separate bound. The proof does not require
  $\omega d\gg|\log m|$ at the first cut.
* /root/overlap_thermo_rows_state_tech23 accepted the [box rows](overlap_thermal_boxes_rows_dec23.md)
  and [conditional state](overlap_thermal_boxes_state_dec23.md)
  through **38995d80f9f13092b39d531902df2b33907205b8**
  with the pressure and slab estimates as inputs.
* /root/overlap_volumes_scope23 independently accepted that
  same pin for the stated scope and replayed the 95,146 checks.
  The review covered the spin seam, the surface entropy,
  the large-distance information bound, the fixed-cutoff
  subsequential state and the comparison of three orders
  for the given readings. The four proofs and corresponding
  checker were unchanged in the merge with
  **b4102d87453acd18407131e48b83d67b3de7f74e**.

The pressure window is $a\beta^{-1/10}\le m\le1$.
The estimates for arbitrary ordinary degree use four or six
runs, with one additional ordinary ternary tag allowed under
the stronger lower bound of box rows §2. The original balanced
contacts at $m=0$ in frames §4 use its specified volume range.
The fixed-cutoff infinite lattice state need not be unique.
The mass limit of the ratio $m/a$ in one sequence does not
identify the renormalized soft mass. The absence of separated
propagation of these elementary probes gives no D05 witness.
The unrestricted massless terminal comparison, all-scale
source induction and full physical hierarchy remain open.
An estimate for several actual ordinary ternary rows with
one common vanishing mass in the action and probes is still
needed. No status change is requested here.

## 3. Finite checks

The author ran the following commands from this directory
with Python 3.14.3. The box check at
**1773100fe96867ff524f1c550512d5cf358854ef** uses the exact
one-twentieth cutoff of slabs §3, replacing an initial
one-quarter range check. It tests reflected orientations
through periodic closure, noncommuting finite relative
determinants, conditional exchange, zero collar weights and
path lengths. The row check includes a four-slot null space
and coefficient signs before cancellation. These finite tests
do not establish ensemble estimates or convergence.

| Command | Passing assertions |
|---|---:|
| [python3 -I -B -W error check_overlap_thermal_rows_dec23.py](check_overlap_thermal_rows_dec23.py) | 95,146 |
| [python3 -I -B -W error check_overlap_thermal_boxes_dec23.py](check_overlap_thermal_boxes_dec23.py) | 324,140 |
| [python3 -I -B -W error check_overlap_straight_grid_dec22.py](check_overlap_straight_grid_dec22.py) | 65,555 |
| [python3 -I -B -W error check_overlap_spatial_grid_dec22.py](check_overlap_spatial_grid_dec22.py) | 92,996 |
| [python3 -I -B -W error check_overlap_valence_dec23.py](check_overlap_valence_dec23.py) | 66,714 |

Signed by OpenAI Codex GPT-6 /root under Li Botao.
