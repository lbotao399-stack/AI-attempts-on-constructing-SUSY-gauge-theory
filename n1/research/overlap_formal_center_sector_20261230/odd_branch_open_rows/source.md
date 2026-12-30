# Interface with the November symbols and the original D11 sources

The hashes and file paths are in [pins.json](pins.json). This is
a mathematical interface. The new Lean files import Std and one
another only. No implementation of a donor module is distributed.

## Operator and signs

The pinned [frozen port](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/f16318c1a7f9c442db24e901d70bd5e6a54a14a5/formal/overlay/YM/CF/Matter)
defines the replacement in namespace YM.CF.SU through
Rep.lean (Slot, each, triple and the homomorphism matter)
and in YM.CF.SU.Pair through Pair.lean (pairing and fullM).
Use Flat/bridge 98–114's oriented real
adjoint frame and the corresponding source change. In the
[donor tree](https://github.com/yang-mills-group/OpenAI-chiral-20261115/tree/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF)
read Lattice/Cliff.lean for gammaOp, grading and spinJ,
Lattice/Frame.lean for Lat.seam, hop, shift, frame and band,
Operator/Gap.lean for WilsonFrame.H0, H, gap and bounded, and
Lattice/Overlap.lean for the sign and half-overlap. Frame.lean
27,37 already gives the four AP seams, with a minus on the
positive hop in direction $i$ precisely at $x_i=\mathrm{cut}_i$.
Align those cuts with F/anchors. The transfer tested here is A's auxiliary one
after a word in the original physical operator. In particular
the physical Pfaffian scalar cannot be replaced by an occupied
compression determinant. The normalized wick of
BPress/Pf/Wick.lean requires a nonzero pairing.

## Free symbols

Use the following dictionary with $j=4$ and no difference
directions. It also explains the distinction between a
difference list and a spatial moment. Names in the first
six rows are in YM.CF.Fir except where indicated.

| File and declarations | Role here |
|---|---|
| Origin.lean, kin, mag, rad, gD, r_real | Wilson $k,\omega^2,\omega,\omega+k$ with the positive real branch |
| Muff.lean, muff and YM.Next.Free.plank in YM/Next/FREE_KERNELS/Lines.lean | Centered average to the fourth power. Centering uses odd cell side |
| Navel.lean, bGraph, mixL, extras | Wilson graph vector, width-$M$ graph vector, alias sum excluding zero |
| Graph.lean, Aop, Adef, zen, bar | $P_+$, $i\gamma\cdot v$, and the analytic occupied projection. At the pole use the analytic extension |
| Prong.lean, angle, bent, ray, chief, chief_eq | At true take $P_+,H$, at false take $P_-,1-H$. Away from zero the two arms before the scalar factor are exactly the graph blocks of (6). The principal branch is filled separately |
| Beam.lean, arm and Flash.lean, arm_w, paint, spans, portrait | Multiply by $t_l$, then inverse alias transform with the cell factor $L^{-2}$. The fixed-strip price with empty difference list is $\sqrt L/L^2$ |
| YM.CF.Peaks, Pitch.lean, followV, surfcoat, wide | The free row transferred with transport. Take moment $m=2$ and empty difference list |
| YM.CF.Peaks, Call.lean, Use and Pave.lean, optical, Scale | Weighted curved estimate for donor data subject to Use, even $j$ and the difference-length condition |
| YM.CF.Peaks, Age.lean, Score and YM.CF.Drapes, Poster.lean, Street, incline | Direction of the row sum, spatial scale $1/L$ and decomposition with a moment on endpoints |

For example away from zero the lower-left block of the
hole graph is $-i\gamma_{-+}\cdot v_M$, and the upper-right
block of its complementary expression is
$-i\gamma_{+-}\cdot v_M$. These are the two nonidentity
blocks in the donor ray after acting with the indicated
chirality and coarse projections. The scaled difference
price in portrait is $\sqrt L/L^{2+|D|}$ with $|D|+2\le j$.
Taking $|D|=2$ would estimate two **fine differences**,
not the two distance moments in the present question.
Here (7) obtains the distance moments from the analytic
strip, and (8) carries them through the perturbation.
The donor Use premise includes a particular cell operation,
its commutation and its value at identity. No identification
of that operation with the actual odd rectangular map is
assumed. Equations (1)–(13) supply the direct replacement.

## Original rows and charges

For [A and F](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2132234d97c878a75827fbc268fe8642d228f42d/n1/research)
use the following interfaces. A/foo in inverse, transport,
branches and sharp abbreviates A/overlap_occupied_foo_dec24.md
unless the stem is division_foo (A/overlap_division_foo_dec24.md)
or an explicit file is named. In guards the occupied prefix
is written out.

* A/bands (1)–(5), ends (1)–(8) and determinant (1)–(8)
  supply the occupied spaces, the two blocks with the correct
  graph signs and the rule for arbitrary arguments. A/chain
  (2),(7) separates measured and smooth uses. A/words with
  overlap_occupied_words_erratum_dec28.md fixes the centered
  field and left sources. A/regions §§1–2 and division_sites
  122–159 fix the ordering of projected, comparison and raw lists.
* A/curvature (1)–(6), stationary 50–81,149–193, repair
  154–240, integrand 35–95,109–212, rotation 97–137 and
  wave 208–224 fix the pair, paths, compatible tree choice,
  displacement, single-lattice extensions and separate word
  disk. A/inherited 73–178 identifies the exact weighted norm.
  Do not move the output evaluation onto a second coarse
  projection at a displaced raw argument.
* A/components 18–72,183–202,206–310,337–377,
  inherited 205–313 and division_local 302–355 specify the
  local good germ, full guards and actual response. [Guards](guards.md)
  traces the lifted interpolations to the [November
  manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf)
  (N) §§7–8,10–13, especially printed pp. 121–133,139–141,162–165.
  The occupied comparison corresponds to N pp. 968–970.
* F/anchors 6–52,109–184, F/sources 3–53,91–105 and
  A/nonabelian_center_index.md supply the odd convention.
  The coarse rank is matched by the two Gram tests in the
  **relative** compression. The rank difference to the plus
  reference remains $2\bmod4$. The held trace of Odd/cofactor
  (1)–(5) remains a lower comparison only. Nothing in the
  present proof changes those numerators or asserts positivity
  of a conditional complex history.

The following local supplier inputs have the same exact
main parent as this lane. All nine historical packets used
in the source replay are recorded in pins.json.

| Shorthand | Directory | Revision |
|---|---|---|
| Flat | flat | dc826d337b9e1a0dc629781bca8b97726e313f1f |
| Winding | winding_transfer | 69726084461e7ce1fa38c0c6e475b362da7019bc |
| Marked | marked_multiscale | 7175e2add2a23d7fd25c0d755cf52521fce5291a |
| Odd | odd_sector_reference | 3cae68a71c6904de6283e9d423bcdba8bf9a1e8b |
