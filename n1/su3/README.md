# One adjoint Majorana on SU(3)

Task `su3-n1-overlap-20270101` under Li Botao's instruction, by OpenAI
Codex (GPT-6), independently cross-audited and repaired on branch
`work/su3-n1-overlap-verified-20270102`. The zero-score contract baseline is
[main at bf467355](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/bf46735512cdf9006add96e01a032e548d3d587d),
with all direct repository citations (including the self-contained pure-gauge,
cell-repair and running supplier proofs in
[`../research/overlap_november_uv_suppliers_20270102/`](../research/overlap_november_uv_suppliers_20270102/README.md))
verified against `d1e63084f971fce72d36a2dd15ac4a5352b6605c` with zero external
manuscript dependencies.
The related [SU(2) overlap discussion](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305)
is background. This directory has its own assessment and changes no SU(2) grade.
Start with [the assembly argument](proofs/join.md) and
[the vacuum statement](proofs/ground.md). These are author submissions.
The independent assessment is computed below. In particular, the proposed
threshold argument in E15.2 is a substantive part of the construction.
It still requires an independent check on the selected trajectory.

[中文复核指南](REVIEW.zh.md) · [独立交叉审核报告](INDEPENDENT_CROSS_AUDIT.zh.md) · [Contract](CONTRACT.md) · [Migration tests and budgets](migration.tsv) ·
[Proof submissions](submissions.json) · [Independent decisions](decisions.json)

Run from this directory with Python 3.10 or later.

```sh
python3 -IB score.py --baseline
python3 -IB score.py
python3 -IB score.py --gate A09
python3 -IB score.py --list
python3 -IB checks/test_score.py
python3 -IB review.py
```

For review, take the receipt printed by `--list`, check the exact evidence
and upstream assumptions against `--gate`, and write the scope decision
in reviews/. Record the gate, reviewer, review type, verdict and receipt
in the note. Bind it by file digest in decisions.json. Proposed includes
reviewed weight. The two columns are never added.

`review.py` writes a searchable offline `review.html` beside this file.
It includes the original acceptance text, the migration requirement,
the proposal, its evidence and its upstream receipts in dependency order.
Rebuild after evidence or review changes. Consult the [source register](proofs/sources.md)
for the exact version of every direct written input; all pure-gauge,
cell-repair and running inputs are reproduced and pinned in repository
(zero external PDF dependencies).

## Proof index

The locked zero state is commit `d4968ea61f203db8a28d27a913f4549cd10e2963`.
The live numbers are computed from the files by `score.py`. Independent
review is still required for each proposal. The dependency list in
a proposal refers to the local inputs it uses. The inherited Map
relationships and common-witness requirements are displayed by
`--gate` and remain part of the scope audit.

| Topic | Arguments | Present boundary |
|---|---|---|
| A and B01 | [finite regulator](proofs/finite.md), [flux](proofs/flux.md), [smooth index](proofs/spectralindex.md), [mass comparison](proofs/mass.md) | All-AP finite vacuum and ternary flux conventions |
| B | [temporal words](proofs/temporal.md), [spatial subsequence](proofs/spatial.md), [two measured halves](proofs/reflection.md), [identification](proofs/joint.md) | The calibrated Gram bound at zero mass is separate from the weak-coupling patch estimate |
| B08 | [rank-two torons](proofs/torons.md), [calibration](proofs/calibration.md), [absolute bounds](proofs/conditioning.md), [charged refit](proofs/charged.md) | Two fixed and one period-scaled zero reading on the calibrated family. B08.5 uses the physical source bound in continuation §3 |
| C | [exact transport](proofs/block.md), [lift](proofs/lift.md), [quartic](proofs/quartic.md), [one loop](proofs/running.md) | Retained fields and original sources, with all their contacts |
| C11–C13 | [compact integration](proofs/compact.md), [extraction](proofs/extraction.md) | All retained coefficients and 68 local readings at the first step |
| C14.1 | [perimeter](proofs/perimeter.md), [floor removal](proofs/floor.md), [heat](proofs/heat.md), [pressure](proofs/pressure.md), [buffers](proofs/buffers.md), [passages](proofs/passages.md), [means](proofs/means.md) | Uniform original mean series at vanishing physical bare mass in three tree orders. See C14.2 for the calibrated noisy hierarchy |
| C15 | [second input](proofs/reentry.md), [positive reserve](proofs/reserve.md), [summation](proofs/gas.md), [pinned comparisons](proofs/pins.md) | Two applications with the full complement. The marginal bound uses the retained scalar. Final vacuum ratios use the independent estimates below |
| C16 | [repair and fine frame](proofs/repair.md), [occupied words](proofs/occupied.md), [bands](proofs/bands.md), [rank changes](proofs/changes.md), [stationary matching](proofs/stationary.md), [endpoint sums](proofs/screening.md) | The auxiliary pair uses the same raw tree throughout |
| C16 | [startup](proofs/startup.md), [integration](proofs/components.md), [cumulants](proofs/cumulants.md), [contraction](proofs/inherited.md), [finite readings](proofs/kinetic.md), [trajectory](proofs/trajectory.md), [rooted columns](proofs/columns.md) | Gauge and wave fits on all four AP axes, local charged ball. Auxiliary columns and physical measured sources have different transport rules |
| C17–C18 | [vacuum](proofs/vacuum.md), [profiles](proofs/profiles.md), [collisions](proofs/collisions.md), [matching](proofs/matching.md), [paired process](proofs/paired.md), [comparison](proofs/comparison.md), [half spaces](proofs/halves.md), [radius](proofs/radius.md) | Simultaneous vacuum selection and auxiliary source bounds on compact physical boxes |
| C14.2, C17 | [variation](proofs/variation.md), [separated bonds](proofs/bonds.md), [Haar comparison](proofs/smoothing.md) | Undivided derivatives with moving columns and all auxiliary data retained. Direct convolution derivative for arbitrary bounded tests of a long product |
| C14.2, C17–18 | [mixed rows](proofs/hybrid.md), [21 local columns](proofs/moments.md), [common noise](proofs/births.md), [incident contacts](proofs/incident.md), [connectors](proofs/connectors.md), [gauge stencils and graphs](proofs/graph.md), [continuation](proofs/continuation.md) | Physical norm on a common sequence, all ternary depths, marked histories, scalar extraction and uniform compact bounds. Renormalized joint insertions use the shrinking prescription of matching §1 |
| D | [tiles](proofs/tiles.md), [paths](proofs/lines.md), [spectral lists](proofs/spectral.md) | Restricted tests. Only the local window reaches vanishing physical mass. The reflected quotient here contains only the vacuum |
| D02.2, D05 | [joint limits](proofs/resolution.md), [interaction](proofs/surplus.md) | Original zero reference, including the full mixed coordinates. The surplus-36 margin is at fixed resolution on side one. See the additional [two-distance test](proofs/cycle.md) for a margin through increasing periods |
| D, variable orders | [schedule](proofs/orders.md), [single step](proofs/orderstep.md), [tangent coefficients](proofs/tangent.md), [ratio](proofs/ratio.md), [same parameters](proofs/common.md), [opposite lines](proofs/opposite.md) | The opposite-line bound leaves the full sharp window open. The current comparison fixes the same massless family |
| D, polynomial fields | [singlets](proofs/jets.md), [derivatives](proofs/descendants.md), [profile transport](proofs/jetmaps.md), [extensions](proofs/extension.md), [reflection](proofs/jetplanes.md), [limits](proofs/jetlimits.md) | Arbitrary fixed lists with contacts, scalar translation correction and coordinate reflections. See the next row for joint control. |
| D04.2, D07.2, D10.2 | [choices and scope](proofs/protocol.md), [open histories](proofs/retained.md), [mixed coefficients](proofs/ordinary.md), [one prescription](proofs/sewing.md), [four-space](proofs/whole.md), [reflections](proofs/planes.md) | All measured and physical lists at the zero reference. Every physical sublist uses one delayed start. Observed auxiliary histories require aligned planes for positivity |
| D03.2.2 | [short-distance tests](proofs/short.md), [Wick comparison](proofs/wick.md), [low ranks](proofs/short_rank.md), [free equations](proofs/freejets.md), [two lattice equations](proofs/deletions.md), [interacting quotient](proofs/nulls.md) | Full SU(3) invariant spaces, including both cubics. Physical quotient dimensions 75 and 184 up to 4 and 9/2, respectively |
| D03.2.2 | [three odd residues](proofs/supercurrent.md), [fixed ratio](proofs/fixed.md), [physical identification](proofs/identification.md) | Common low physical fields and the conserved line at zero mass. Individual measured equation contacts and charge normalization remain separate |
| E | [mixing](proofs/mixing.md), [Ward variation](proofs/ward.md), [subtraction](proofs/subtraction.md) | Finite identities and local subtractions |
| D03, E07–E13 | [replacement](proofs/replacement.md), [products](proofs/products.md), [differences](proofs/differences.md), [force](proofs/forces.md), [breakings](proofs/breakings.md), [poles](proofs/poles.md), [first variation](proofs/first.md) | Ordered finite insertions, including a cubic symmetric invariant and repeated sites |
| E14–E16 | [displacement](proofs/stress.md), [ordered responses](proofs/ordered.md) | Initial contacts and ordered poles. The common threshold is addressed separately below |
| D, E, F | [one incidence](proofs/onecontact.md), [inversion](proofs/inversion.md), [normalization](proofs/low.md), [stress](proofs/tensor.md), [local algebra](proofs/shells.md) | The charge conjugation odd sector is included directly in the single-field argument |
| D, E, F | [magnetic sectors](proofs/magnetic.md), [periodic comparison](proofs/periodic.md), [trace insertion](proofs/scale.md), [energy sign](proofs/sign.md), [selection](proofs/selection.md) | One zero-energy four-space state after taking the cutoff limit on each fixed side |
| D, E, F | [two-field Ward identities](proofs/singlecone.md), [two-point covariance](proofs/singleangles.md), [spectral estimates](proofs/tails.md), [two reflection directions](proofs/quadrants.md), [exterior shells](proofs/exterior.md) | Projection only on single multiplet fields suffices for the outer integrals |
| D, E, F | [merged occurrences](proofs/many.md), [contact coefficients](proofs/contacts.md), [orders](proofs/nested.md), [closed charges](proofs/fullcone.md), [covariant coordinates](proofs/covariant.md) | Completed polynomial marginal at zero mass. See E07.2 and D01.2 for measured-link variations and the positive sea |
| D06.2 | [group action](proofs/lorentz.md), [local frames](proofs/localmotion.md), [graphs](proofs/grids.md), [joint law](proofs/motion.md) | Rotations and reflections for physical fields and measured rows on moved grids |
| D11 | [center backgrounds](proofs/background.md), [scalar cost](proofs/sectorscalar.md), [symmetry data](proofs/data.md) | All 729 ternary fluxes, with the untwisted physical state kept separate |
| D08, D09, E09 | [joint space](proofs/jointspace.md), [energy](proofs/energy.md), [shrinking groups](proofs/cluster.md), [density](proofs/density.md), [local algebra](proofs/locality.md), [normalization](proofs/normalization.md) | Full polynomial fields with coincidences, common energy domains and the physical supercurrent |
| D12 | [compressed algebra](proofs/center.md), [representations](proofs/phase.md), [supported selection](proofs/sector.md), [distant insertions](proofs/prepare.md) | One extremal vacuum with the short-distance quotient. No uniqueness assertion across phases |
| F01–F05, E11 | [localized charge](proofs/plateau.md), [infrared estimate](proofs/filter.md), [domains](proofs/domains.md), [separated identities](proofs/separated.md) | Energy bounds and locality before a positive threshold is available |
| E14.2, F07 | [stress integral](proofs/momentum.md), [real averages](proofs/real.md), [translations](proofs/translations.md) | Same stress normalization in the translation group and the local action |
| E07.2 | [Haar variation](proofs/hard.md), [incidences](proofs/incidences.md), [edge coefficients](proofs/edgejets.md), [isolation](proofs/isolated.md), [curl](proofs/incurl.md), [normalization](proofs/bareflux.md), [six weights](proofs/sixweights.md) | Physical links and original current, with fixed kinetic readings |
| E07.2 | [octet path](proofs/pathlog.md), [exterior](proofs/passive.md), [products](proofs/passiveproduct.md), [detectors](proofs/detector.md), [multiple insertions](proofs/multiple.md) | Separate estimates on a full exterior and on ordinary probes |
| E07.2 | [inspection](proofs/inspection.md), [release](proofs/release.md), [one-site gain](proofs/onesite.md), [walks](proofs/walks.md), [rays](proofs/raytensor.md), [assignments](proofs/assignments.md), [defect](proofs/criticaldefect.md) | All measured marks with the original masks |
| E08.2, E10.2, E12.2 | [variation](proofs/marked.md), [allocation](proofs/allocation.md), [clover test](proofs/elementary.md), [two marks](proofs/twomarks.md), [equations](proofs/equations.md) | Both actions and secondary hits before restriction |
| E15.2 | [compression](proofs/compression.md), [finite parts](proofs/finiteparts.md), [curl](proofs/rim.md), [six-letter calculation](proofs/ring.md), [six modes](proofs/sixmodes.md), [triple](proofs/triple.md), [nonvanishing](proofs/nonzero.md) | Chiral coefficient on one magnetic comparison torus and its transfer to AP. Includes two colour-odd insertions |
| E15.2 | [descent](proofs/descent.md), [translation test](proofs/hook.md), [threshold](proofs/threshold.md), [moments](proofs/momenta.md) | The zero-momentum expansion requires a common spectral threshold across components |
| E13.2, E15.2, E16.2 | [equation columns](proofs/auxiliaryjets.md), [numerical change](proofs/normalproducts.md), [residues](proofs/residues.md), [anomalies](proofs/anomalies.md), [transpose](proofs/transpose.md), [current pair](proofs/currentpair.md), [consistency](proofs/consistency.md), [triple action](proofs/triplehit.md), [hierarchy](proofs/family.md) | Extra cutoff equation insertions use the original variables. Their numerical contacts survive elimination |
| F06, F08–F09 | [action](proofs/action.md), [surface](proofs/surface.md), [brackets](proofs/brackets.md) | The four real charges and physical momentum on the common core |
| D01.2 | [positive mass](proofs/sea.md), [stopped integrals](proofs/seastop.md), [cell](proofs/cellrow.md), [pole](proofs/reset.md), [two ends](proofs/twoends.md), [probes](proofs/seaprobes.md), [sharp values](proofs/sharp.md) | Grouped cuts on the actual occurrences with a positive residual mass |
| D01.2 | [current bounds](proofs/currentbound.md), [Ward disk](proofs/warddisk.md), [fixed test](proofs/wardweight.md), [mass subtractions](proofs/massproducts.md), [soft identities](proofs/softrows.md), [hybrid](proofs/masshybrid.md), [radii](proofs/massradius.md), [windows](proofs/masswindows.md) | The smooth test is selected once before the coupling. No new fit on a massive reading |
| D01.2 | [mass defect](proofs/massdefect.md), [angle](proofs/massangle.md), [six readings](proofs/sixreadings.md), [exchange](proofs/exchange.md), [uncut](proofs/uncut.md), [assembly](proofs/residual.md) | One family for every gate, with the cutoff removed before the volume limit |
| F10 | [vacuum](proofs/ground.md), [one radius for all real rows](proofs/sametime.md), [chain of implications](proofs/join.md), [pinned sources](proofs/sources.md) | Joint kernel in the selected phase. The real equal-radius product limit additionally uses the E15.2 threshold |

## Replay

The score uses only the Python standard library and reads the pinned
`../milestones/ledger.json` from the baseline. Numerical and symbolic
regressions were run with NumPy 2.2.6 and SymPy 1.14.0. Use
`python3 -IB verify.py` with those dependencies available to Python
or supplied via `PYTHONPATH` to the child processes. This runs each
finite check in a fresh interpreter, with assertions enabled, and
checks the exact C13 arithmetic file against its proof. The small
flux diagnostic is outside the physical collar. Finite tests carry
no mathematical acceptance weight by themselves.

For an extracted review archive, run `python3 -IB audit.py --tree ../.. --order`
to verify imported file bytes and cited numbered headings. From a Git
checkout add `--git` to compare blob IDs against the baseline (and confirm
`0 external PDF locations`). The default audit checks the receipts, explicit
proof links and citation register without requiring those additional files.

To prepare a review archive from a committed checkout, use
`python3 -IB snapshot.py /path/to/baseline /path/to/new.zip`.
The destination must be new. The script includes the assessment,
the current proof and check files, and the direct repository inputs.
It checks their digests and writes an offline index and SHA256SUMS.
