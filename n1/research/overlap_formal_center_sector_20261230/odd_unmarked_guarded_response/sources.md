# Source interfaces

The file identifiers, assembly commits, trees, prerequisite
ZIPs and manifest versions are in [pins.json](pins.json).
The audit in [receipt](receipt.md) is local. The primary
input for this lane is fixed to the source revision below.

## Analytic inputs and uses

[N](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf)
uses printed pages, blob 693327be07b624cd7c98344da10f6c6bab533fbb,
SHA-256 1b010c933d7fa42ac693b6f3fba27ff1a7b9e32564d811ba5f66e10c814fac24.

Use N for the gauge construction. The original paper's
other matter representations supply no odd-sector conclusion
here. Printed pages and equations identify the inputs.

| N | Use |
|---|---|
| pp. 36–43, 48, 56–59, 69, 73 | rooted minimizers, sampling density, tree gauge, strict excess, stationary maps, row moments and tree coercivity |
| pp. 111–121, (10.6),(10.9)–(10.16) | local strip, thresholds, selected subtractions, frozen data |
| pp. 122–133, (10.17)–(10.31) | orientation, principal windows, ordered products, numerical and protected response |
| pp. 134–142, (11.1)–(11.8) | exact slice and default deletion order, hard inputs and profile roles |
| pp. 149–155, (12.3)–(12.9) | Taylor degrees, shared rare events, density, fixed-argument differentiation |
| pp. 161–165, (13.4)–(13.11) | singleton, local gauge paths, direction norm and spatial jets |

[A](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_adjoint_20261205)
uses the shorthand `overlap_occupied_NAME_dec24.md`
or `overlap_division_NAME_dec24.md` for division_NAME.
[F](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_d11_nonexact_center_flux_20261226)
is the original nonexact center-flux packet.

* A/gauge_weight, measure_and_chiral, A09, F/anchors §§1–2
  and F/Flux.lean give conventions, the four-seam transfer and
  period arithmetic. F/Flux.lean alone does not prove index or
  positivity. A/overlap_ap_target_dec25 §1, trajectory (8),
  stationary 16–62,149–165, reset 69–186,237–279 and wave
  149–163,208–224 give the common A parameters, telescope,
  stationary history and analytic word variation. Use the
  external periods only on the actual Odd charts.

* A/integrand §§2–3, regions §§1–2 and repair §§1–3
  give physical tags, regular inputs, exceptional predicates
  and open versus contracted word conventions.
  A/startup 27–46 excludes the open-test boundary from its
  identity. Use N's displayed strict-excess convention when
  testing the one-sided jump in Cut.
* A/components 16–120,122–205,206–377,378–416 fixes the
  one-step domain, complex density, zero-wave subtraction,
  short Taylor and long paths, and individual decorated
  costs. A/overlap_spin_gaussian_dec25.md 165–205,263–332
  gives signs, ordered expansion and modulus conversion.
  The weighted path sums, real short jets and off-plateau
  protected equality or bound on each actual label are
  required wherever invoked. The integrated hit theorem
  of A/components is not a premise.
* A/inherited 47–178,205–330 supplies the original
  opposite-type input, both inverse comparison paths,
  radial end sum and slot weighting. The extra orders of
  the noise argument are proved in Guards (12), then used
  with six derivatives of the incoming old tensor only.
  A/wave 149–163,208–224 distinguishes the additive
  exponent disk from the disk on decorations.
* Use the project conventions and route descriptions pinned
  under main, including both AGENTS files, CONTRIBUTING,
  NOVEMBER-CONSTRUCTION-PRIORITY, COORDINATION, the N1
  catalog, obstructions and research index. No external
  mutation or route status change is part of this work.

## Sibling packets

All are isolated descendants of the same main pin. None is
incorporated as a Git parent or duplicated in this change.

| Packet | Commit | Used as |
|---|---|---|
| Marked | 7175e2add2a23d7fd25c0d755cf52521fce5291a | local §§1–3 and step §§1–2, held reads, key injection, hit and occurrence sums |
| Winding | 69726084461e7ce1fa38c0c6e475b362da7019bc | generated, repair, comparison through 421, unmarked local inputs under the extension in Odd/charts |
| Odd | 3cae68a71c6904de6283e9d423bcdba8bf9a1e8b | charts, cofactor (1)–(5), stop (10), without using lower hypothesis (18) |
| Rows | 36f5c076db1ad61fa50cc739d40cf606f79241ef | inverse (5)–(7), transport (12)–(13), branches (14)–(15) and 237–308, guards (G1)–(G6) |
| Hard | b96b53ccc13c51f95ea65531f20fa6fdc802e528 | integration 170–271 for branch and joint event conventions only |
| Seed | e0b9ef4e441849000671db2aeb75628dbfbe8dce | sources 58–67 and connected 89–95 identify the open ordinary input |

Seed was still under separate parent review at delegation.
This lane needs no marked recurrence. Odd/normalization
(10) specifies the stop. Its later lower-bound hypothesis
is unused. In particular the mixed local tests here do not
assert nonzero cofactor at a particular field. Rows supplies
individual compatible end estimates only under its own
branch assumptions. No Hard assignment or energy conclusion
is imported to pay an unforced hold.

## Formal interfaces

The frozen [port](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/f16318c1a7f9c442db24e901d70bd5e6a54a14a5/formal)
has the adjoint matter and paired structure under
`formal/overlay/YM/CF/Matter/{Rep,Pair}.lean`.
Use the real form identified in Flat/bridge.
The [donor](https://github.com/yang-mills-group/OpenAI-chiral-20261115/tree/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF)
provides `Lat.seam`, `Lat.hop` in Lattice/Frame.lean and
`WilsonFrame.overlap` in Lattice/Overlap.lean. The latter
contains the factor one half. No normalized vacuum Wick
interface is invoked on the odd support.


* `OddCut.closed_cut`, `circulation_pairing` and
  `vanishes_iff_balanced` take oriented lists with a Boolean
  hold per edge. Identify equal cell vertices first. Apply
  the identity in each Lie basis coordinate, by indicator
  expansion of a potential. `cell_curl`, `one_hold` and
  `cell_vanishes_iff` test the collapsed face. The formal
  scalars are integers. Indicator expansion on the same
  finite list gives the real version by linearity.
* `OddScore.mixed_recurrence` takes ordered log jets indexed
  by nonempty direction sublists, with the innermost
  differentiation listed first. `mixed_bound` uses a weight
  $D_0 R_0^{k-1}$ at positive order, $D_0\le R_0$. For (6)
  after the common direction factor is removed use
  $D_0=B$, $R_0=1+B$. The Lean majorant is integral, allowing
  positive rational scaling by `mixedAux_scaled`. The real
  norm estimate is proved directly by Hölder and the same
  weight inequality. `bell_values`, `score_recurrence`,
  `even_log` and `centered` certify the finite constants and
  the one-direction polynomial identities in Cut (4).
  The common directional denominator of order $k$ contributes
  its $k$th power by `score_scaled`. There is no Lean
  Gaussian or analytic continuation assumption.
