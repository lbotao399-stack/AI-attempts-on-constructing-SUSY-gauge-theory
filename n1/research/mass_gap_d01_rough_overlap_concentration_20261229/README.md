# Rough microscopic concentration in the actual low spectral projection

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task overlap-adjoint-20261205, D01.2 and XuGap U08–U09.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
[Input main](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/a2f5e495fa70bd728daa44368b9b78a4747fb44e).

## Result

For the admissible $SU(2)$ adjoint half-overlap let $E_p$ be one
fundamental Wilson deficit and let $r_p$ be the fundamental chord.
A ball with
$$
 \sum_{p\ {\rm meeting}\ B_R,\ r_p\ge\kappa} E_p\le27/4-\eta
$$
for fixed $\eta>0$ and sufficiently small $\kappa R^2$ obeys
$$
    \|\mathbf1_{B_r}\mathbf1_{[0,A/R]}(|D|)\|
                      \le C(r/R)^\alpha,\qquad 1\le r\le R .
$$
Use concentric balls in a lift, $A$ fixed, $C<\infty$ and some
$\alpha>0$. This is a statement about the actual lattice spectral
projector, including zero. A small ball holding a fixed fraction
of even one low vector therefore requires at least $27/4$ in the
limit on the growing surrounding region, also on the bare faces
above $64t$ when $tR^2\to0$.

[Earlier Cores](../mass_gap_d01_localized_overlap_energy_20261229/cores.md)
gives higher energy thresholds with additional local smallness.
This argument handles the case of a rough plaquette at the site
of a large spinor, and permits substantial mass elsewhere.
It keeps the fixed collar. The local exponent is existential.

For fixed-order physical observations, [Sampling (2)](sampling.md)
bounds the sharp replacement in absolute variation at arbitrary
rank if, up to a small operator norm error, each sampling ball
can be covered on the original low space by separated microscopic
regions carrying at most two quaternion lines each. The number
of regions can increase. See Sampling §1 for the exact tests.
There is no test on the unfiltered comparison column.

For independent masks on six low slots, [Slots (1)](slots.md)
needs **one** participating height with inverse-polynomial trace
on the level-one strong action set. This includes a single
participating low vector with appreciable small-ball mass as in
[Windows §2](windows.md), regardless of rank or ties. The proof
uses an ordinary site pair and an unfiltered row simultaneously.
It also gives a fixed-degree statement and a stronger eight-slot
test. The ordinary slots can have either chirality.

## Reading order and limits

1. [Faces](faces.md) puts the four links of a plaquette in common
   frames and uses orthogonality between its Clifford rows. Adding
   the squared losses of two unrelated norm bounds wastes the
   margin needed below.
2. [Spectrum](spectrum.md) compares the scalar lattice Green form
   with the continuum one plus a bounded correction. A sufficiently
   small total action gives a chiral gradient estimate on one sign.
3. [Extension](extension.md) cuts on a low-energy sphere and extends
   the field to a temporary torus with flat exterior, retaining the
   exact link transports on the core. A common translation in the
   annulus controls the lattice traces. The cubical index and a
   free exterior estimate force both signs if one low mode remains.
4. [Concentration](concentration.md) localizes on a scale with
   small relative growth. The auxiliary torus is discarded.
5. [Windows](windows.md) uses the actual strong-face reserve
   and full positive sources. The old tilt fraction $15/16$ would
   give less than two powers on the new threshold. With the
   higher chord cut the fraction $.99$ leaves a positive residual.
6. [Sampling](sampling.md) charges distinct regions inside one
   physical cell using actual ordinary positions. Two uncharged
   extra directions could defeat the count. The single extra
   line from the unfiltered comparison is allowed.
7. [Crossed](crossed.md) omits two distinct directions from the
   complete positive source. A surviving opposite partner forces
   a projection. An exact kernel direction uses its compulsory top.
8. [Slots](slots.md) charges the tail after excluding one line
   by the whole determinant at the tied height, and sums with
   no count of singular values.

This extends the conditional sharp comparison of
[Several](../mass_gap_d01_paired_cell_sampling_20261229/several.md).
In particular multiple pairs within one cell can now have
witnesses more than polynomially many lattice spacings apart.
The arguments leave open the contribution of the complementary
histories, including uncontrolled intermediate radii and high
local multiplicities. The next step is to estimate those
histories under the positive source sums with their original
divisor. Vacuum probabilities alone would miss kernel sectors.
No unconditional D01.2, XuGap proof or score change is claimed.

## Checks

From this directory use the toolchain and built Mathlib dependencies
in [the XuGap project](../mass_gap_formal_20261227/lean-toolchain)
with its [manifest](../mass_gap_formal_20261227/lake-manifest.json).
The local input digests are in [the source list](sources.sha256).
The scripts adapt the checks of
[#1592](../mass_gap_d01_localized_overlap_energy_20261229/check_sources.py)
and [#1587](../overlap_e08_same_source_coincidences_20261229/verify.py).
The operator diagnostic uses the spin conventions of
[the earlier numerical checks](../mass_gap_d01_localized_overlap_energy_20261229/check_overlap.py).
Use the following commands. The Git check requires the input
commit. The numerical option requires NumPy.

~~~sh
python3 -I -B -W error verify.py --sources-only --git
python3 -I -B -W error verify.py --finite-only --numerical
python3 -I -B -W error verify.py --lean-only
~~~

The default runs the local digests, standard-library tests and
Lean stage. An optional --november path checks the PDF blob in
Windows. The Lean 4.19.0 stage uses trust zero with fresh outputs,
then one import of all six modules with all 40 public axiom
reports repeated. The permitted axiom list is propext,
Classical.choice and Quot.sound.

* [FaceConstants](FaceConstants.lean) and [JointRows](JointRows.lean)
  check the corner and spin arithmetic and the Hilbert space
  estimates given the row and adjoint identities.
* [PolarLoss](PolarLoss.lean) and [GreenPrice](GreenPrice.lean)
  check the square-root remainder, potential norms, multiplier
  reduction, absorption and numerical action margins.
* [Witness](Witness.lean) checks the visit count, deletion,
  counterexample with two exceptions and squared loss budget.
* [Omissions](Omissions.lean) checks the balanced capacities,
  exclusion sum, mixed kernel error, powers of the two sign
  norms, kernel tail and final exponent.
* [Constants](check_constants.py) checks 1,600 exact corner cases,
  20,480 prices and 163,184 momentum points. It checks the failures
  of the old reserve and separate row bounds.
* [Witnesses](check_witnesses.py) checks 622,638 repeated-side
  assignments, 19,545 block costs, 8,748 spatial cases and
  4,094 restrictions, including a two-exception negative control.
* [Quaternion tests](check_omissions.py) compute full bordered
  determinants by exact Gaussian integer elimination in 1,566
  cases, including both signs of the kernel. They check two
  negative controls, 6,082 splits, 186 small-degree selection
  patterns and recovery of the omitted lines from 9,600 lists.
* [Lattice](check_lattice.py) checks 1,062 squares, 558 across
  spin seams, with 15,203 comparisons on full operators and
  their components. The largest chord tested is $1/120$.

The continuum gauge extension, operator identifications, analytic
estimates and physical measure arguments are mathematical proofs
for review. The formal and numerical checks cover the stated parts
only. The discussion entry records the scientific commit and review
handoff.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
