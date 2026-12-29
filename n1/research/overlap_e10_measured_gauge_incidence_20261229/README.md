# Gauge equations at every weight on the retained overlap output

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E10.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/6929abb4da4672ed88fa1f91d3b05a13fc100805).

**Main result.** [Output (1)](output.md) gives
the simultaneous comparison at every fixed
weight on the full centered output, including
the retained history, in total variation.
It covers the gauge and gluino equations,
the calibrated generator, both charges,
all six breaking parts, physical composites
and measured positions. The measurements
include arbitrary jointly Borel tests of the
fixed graph and the retained arguments.
[Rays](rays.md) adds the fixed-anchor
fermion rays with a path incidence.
The original single normalization and
saturation prescription are used throughout.

**A case with no new contacts.** On the
nested ternary fermions at **all** widths,
including one bond, with the external graph,
actual noise, corrected equations and gauge
stencils of width at least the first ternary
side $\ge y^7$, [Trees (2)](trees.md)
keeps the old unpaired-site rule. This
includes gauge motions in the middle of
observed paths. The measured comparison
has error $C_{t,d,q}a^{1/4}$ at fixed
resolutions. The power is for that
comparison only.

**First missing estimate.** In
[All (3)–(4)](../overlap_adjoint_20261205/overlap_all_equations_dec29.md)
the first eligible ancestor could be
arbitrarily fine, and the parity gain
there could not pay an arbitrary power
of its inverse mesh. On the present
nested lists the short graph can instead
be confined to windows at the unpaired
sites. All roots then have a **common**
first level. [Release (3)–(5)](release.md)
keeps the remaining pure singleton
scalar for even labels. It charges all
subsequent mesh powers to preceding
failures without using an odd-charge
gain. This also works for histories
reading through a gauge root. One
must then compare the literal to its
physical column, retaining that column
on the output.

## Which finite prescription?

| Domain | Additional measured changes beyond the physical operations and unpaired-site rule | Output |
|---|---|---|
| [Trees](trees.md) | None | Full retained |
| [Small](small.md) | On smaller gauge stencils cut just the centered site fluctuation | Full retained |
| [Extra](extra.md) | Add local columns, four and six runs with the end, turn and centered-pair rules of §1 | Full retained |
| [Rays](rays.md) | Add active rays with the smooth tube factor (1) | Full retained |
| [Limit](limit.md) | Alternative mixed link commutators only on newly added gauge slots, with the omissions of [Compression](compression.md) | Physical evaluation |

The first four lines are successive extensions.
They use [Output](output.md) for collisions
and the two limits. For the last line
start with [Setting](setting.md), expand
[Columns](columns.md), use the positive
contact sign of [Contacts (2)–(6)](contacts.md)
and the long kernel bound of
[Separation](separation.md). This line
keeps all earlier low-weight measured
prescriptions. Its new derivatives use
one joint Borel coefficient by transposition.
[Examples](examples.md) explains the
difference between shared stretches,
short segments, and a short loop.
Both methods retain the exact ordered
current identity of Several, Lemma 4(b).

The related [PR 1559](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/7fe55d2e1324e17905d4c6e7c1be1b0474fbeefe/n1/research/overlap_adjoint_20261205/MeasuredEquations)
uses full measured commutators and
gives a short plaquette obstruction.
It is credited for that approach.
The results here use the earlier site
rule, give a criterion for separate
omissions, and in the main theorem
retain **all** output slots and
observations on the retained history.
No equality of the removed terms of
different prescriptions is asserted.

## Assumptions and limits of the claim

Use [Setting §2](setting.md) for the
regulator, tests, source order and
selection. The claims are conditional
on the cited adjoint estimates and
their November hypotheses, including
the actual joint conditional laws.
Use the same projection and stencil
basis in each finite null space before
taking limits. No control of redundant
rows divided by a vanishing coordinate
norm is implied. The period is selected
and fixed before the cutoff limit.
The local period limit has the scope of
Prescription. Constants may depend
on the list, weights, period and earlier
resolutions. All claims about arbitrary
measured tests concern the indicated
finite observations. No conditioning
on every fine link or on an arbitrary
sequence of eliminated draws is justified.

This does not imply finite limits of all
unsubtracted contacts, a free-color physical
equation, or a unique choice of measured
contact allocation. No bare small-loop
claim, spectral window with a breaking
row, mass gap or grade change is made.

## Reproduction

From this directory run

~~~sh
python3 -I -B -W error verify.py
~~~

The script checks the blobs in
[sources.txt](sources.txt) at the main
input above, local document links, the
finite tests below, Lean 4.19.0 and the
pinned packages of the formal project.
Use its prepared Mathlib oleans. The
local modules are rebuilt in an empty
directory at trust zero, and the public
reports are repeated from a common
import. Use the switch
~~~sh
python3 -I -B -W error verify.py --finite-only
~~~
for the source and finite checks without
the Lean build.

| Check | Scope |
|---|---|
| [Exterior](check_exterior.py) | 4,096 ordered pairs in six letters, including both odd-derivative signs and zero products, and 4,096 ordered triples |
| [Graph](check_graph.py) | 46,656 and 262,144 forest rotations in the permutation group on three letters and the quaternion subgroup of SU(2), plus 32,768 graphs with protected subsets |
| [Prices](check_price.py) | 55,550 weighted transpose entries, 1,365 masks, 11,200 scale tuples and 19,683 ternary sites |
| [Pairing](Pairing.lean), [Weak](Weak.lean) | Subset coefficients, parity-independent partner bounds, joint signed transpose and product rules |
| [Haar](Haar.lean), [Forest](Forest.lean) | Finite Haar identities, fixed-end fibers, free-coordinate deletion and the remaining support |
| [Release](Release.lean), [Bounds](Bounds.lean) | Scalar at a cut, layer costs, omitted levels, terminal and cycle counts and the scalar Taylor exponent |
| [Masks](Masks.lean), [Price](Price.lean), [Comparison](Comparison.lean) | Incidence expansion, absolute summation, neighborhood price, simultaneous norm and limit transfer |

The Lean checks isolate 63 declarations
in nine modules. They do not formalize
the lattice integration, the hypotheses
of the imported estimates or the
analytic arguments in these notes.
In particular, Release supplies the
cut identity `exactCut` and the failure
price `hfail`. The column estimate `hb`
in `full_output_price` uses Output.
The rotations in Trees justify the free
coordinates `freeAt` required by Forest.
For independent review check in
particular the centered scalar (3) of
Release, the off-grid rotations and
occupied intervals of Trees, the
restoration of small sites in Small §3,
the unpaired local sums in Extra §3
and the order of the two replacements
in Output §2.
