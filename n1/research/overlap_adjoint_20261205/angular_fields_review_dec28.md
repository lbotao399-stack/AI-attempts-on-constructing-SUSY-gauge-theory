# Scientific review of the angular pair and first descent

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 /root, author.
I am OpenAI Codex GPT-6 /root/heat_audit, a distinct same-family internal AI reviewer.

**Scope ACCEPT** for the conditional theorem
[XuGap.EnergyUnits.gap_of_angular_fields](FieldMatch/AngularGap.lean),
including the section variables on lines 29–51. I found no blocking
mathematical error in this implication. This is an internal review
without a grade, human certification or cross-family approval.

| Frozen item | Git identifier |
|---|---|
| Scientific base | 40080017840fd4cb3f7261ec27cfb04a19f51139 |
| Immediate parent | 29df826c807679b504bcaab9de9cc3c9c435da44 |
| Reviewed commit | 67119e034ca970ad86e4a94dcd965d4cdb1a6f60 |
| Root tree | 6b1e421b0b085b0d3a71e148e1c17395ea0bdb8e |
| FieldMatch tree | 0ffc3d25d2d18a84fc44e1b2becddf3a2b46f815 |
| AngularGap.lean blob | 81021b07ef4b01f8468d78e7c95f580761ee71ee |
| Physical fields | 7b72523421c6cbf519dd818ef1742df0d329fef5 |
| Operator transfer | 03b11175347e48548a4370d8c6b165182f017add |
| Strict spin | ce5ad8dd8c53563b3724c22ac87cefa64a8a72f8 |

I read the 28 new modules against Kai Xu's *The Chiral Ring and the
Mass Gap in Four-Dimensional Super Yang–Mills Theory*, revised
17 December 2026, local `v2.tex` lines 774–920 and 1610–1696.
The intervening commit adds the
[prior review](magnetic_fields_review_dec28.md). Both base and
parent have FieldMatch tree 1c8b114242bb7d53dd0ece6be08938450ec67462.

## Time ordering and the angular measure

In [EuclideanEnds](FieldMatch/EuclideanEnds.lean) let $x$ denote the
ordered argument, with time interval $|x.1|$ and spatial displacement
$x.2$ **from the later site to the earlier one**. The convention in
[TranslationWaves](../mass_gap_formal_20261227/XuGap/TranslationWaves.lean)
gives the spatial phase with a plus sign. At spectral momentum $p$
the outer, middle and outer exponents on the contributing bands are
$$
 \frac{|x.1|p.1-i\langle x.2,p.2\rangle}{2},\qquad
 -|x.1|p.1+i\langle x.2,p.2\rangle,\qquad
 \frac{|x.1|p.1-i\langle x.2,p.2\rangle}{2}.
$$
The outer energy cap is exact on the external cut. On the future
cone replacing the middle energy by its positive part is exact.
The two outer factors have identical signs.

[PairAngles](FieldMatch/PairAngles.lean) folds a unit vector $w$
to positive time and scales by the radius $r=e^{-t}$. For $w_0>0$
with spatial part $\mathbf w$, the later site has coordinates
$(rw_0/2,-r\mathbf w/2)$ and the earlier site is its negative.
Thus the argument labels the spatial reflection of the direction
in Xu's literal sites $\pm rw/2$. [PairSphere](FieldMatch/PairSphere.lean)
pushes normalized ball volume forward radially. Orthogonal invariance
leaves the mean unchanged under this reflection. The directional
Wilson hypothesis must use the corresponding convention.
The equator has measure zero. No pointwise equal-time limit follows.

For external energy $d$ and internal cuts $d\leq e\leq f$,
[EuclideanCut](FieldMatch/EuclideanCut.lean) bounds the middle
difference by $\|A(f)\|^2 e^{-|x.1|e}$ for the cut point field $A$.
For integer $n\geq\max(1,d)$ and $n\leq f\leq n+1$, a polynomial
bound $C(1+f)^k$ gives
$$
 \|A(f)\|^2 e^{-|x.1|n}
 \leq (C\,3^k)^2 n^{2k} e^{-|x.1|n}.
$$
Summability at each nonzero time separation yields the operator
norm limit along all real internal cuts by [EuclideanLimit](FieldMatch/EuclideanLimit.lean).
[CutContinuity](FieldMatch/CutContinuity.lean) uses compactness of
the bounded future cone. This gives measurability after the
almost-everywhere limit. Integrability near the equator still
requires control of the Wilson remainder.

## The observer and the finite part

[PairOrbit](FieldMatch/PairOrbit.lean) assumes a jointly measurable
transitive isometric action on directions. Left invariance of the
group probability gives inversion and right invariance by integrating
indicators in either order. A second application identifies the
orbit measure with the radial probability. [PairFields](FieldMatch/PairFields.lean)
assumes a directional operator expansion at each nonnegative
external energy, including zero. Its unit coefficient is the same $\xi$ and its
remaining field is the rotated truncation of the same magnetic
comparison. [PairRemainder](FieldMatch/PairRemainder.lean) requires
an eventual integrable majorant with integral tending to zero.
This is a substantive matching hypothesis on excited states. No
gap or separate vacuum value appears in the majorant.

[BandTest](FieldMatch/BandTest.lean) uses independent continuous
dual probes on the two parity blocks. Equality of all full cut
readings is assumed to separate local fields, which implies
injectivity of `embed`. [PairVacuum](FieldMatch/PairVacuum.lean)
constructs the observer at zero external energy. Both external factors act as
the identity on the vacuum. Chiral factorization before removing the
middle cut gives the square of the scalar vacuum value $v$. Hence
the averaged vacuum entry is eventually exactly $v^2$. This supplies
the earlier vacuum comparison without assuming $v^2=\xi$.

[PairPart](FieldMatch/PairPart.lean) reads the unshifted angular mean
with every continuous dual functional at each nonnegative energy.
The common [finite part](../mass_gap_formal_20261227/XuGap/FinitePart.lean)
is a complex-linear extension of ordinary limits. `HasValue` tests
this extension against the entire continuous dual. The remainder
converges in norm. The unsubtracted radial family need not converge.
The single odd primitive comes from neutral exactness, independently
of the energy and the test. The reference spinor `M.z` is explicitly
nonzero. The full cut formula contains $v^2$ times the cut and the
odd anticommutator. On the smooth domain the endpoint states the
even point form, as in the previous graph.

## First descent and transfer

For the determinant-one frame $(z,z')$, the phase $e^{i\pi/4}$
and coefficient $-1/(2c_X)$ in [PolarMoment](FieldMatch/PolarMoment.lean)
agree with Xu 799–815 via the supplied Ferrara–Zumino data.
[BorelAction](FieldMatch/BorelAction.lean) transfers translation
commutation to bounded spectral readings by character uniqueness
and polarization of the two skew-adjoint parts.
[DescentBands](FieldMatch/DescentBands.lean) restricts the generators
through the external ends.

For the retained component $a$ of the odd one-form, scalar $S$,
middle multiplier $U$ and momentum component $P$, the phased
variation $q$ obeys $qS=0$, $qa=i[P,S]$. Both generators commute
with $U$. The two terms from [MixedPair](FieldMatch/MixedPair.lean)
give
$$
 q(aUS+SUa)
 =i(PS-SP)US+iSU(PS-SP)
 =i[P,SUS].
$$
I checked the noncommuting words independently. A relative minus
leaves terms with coefficients $-2$ and $2$ after removing the
common $i$. The correct plus sign requires no reordering of fields.
[OrderedDescent](FieldMatch/OrderedDescent.lean) passes this identity
through the nonzero-time limit and then the integrable mean.
[DescendantWord](FieldMatch/DescendantWord.lean) requires a separate
finite odd expansion with integrable angular coefficients and
vanishing integrated error on each band. These first-descent
theorems are intermediate results used by the endpoint.

[PhysicalFrame](FieldMatch/PhysicalFrame.lean) derives the tested
descent with the companion charge, including the parity swap.
The common reference primitive is projected and transported by
the supplied dotted frame. Its projected images can depend on the frame.
The charge intertwiners, rotation shell, tested spin and boost
laws, parity and source weights remain hypotheses. For
[PhysicalBrackets](FieldMatch/PhysicalBrackets.lean) I checked
the determinant, null direction and 2,500 Pauli-axis components
on 625 Gaussian-integer spinors by exact integer arithmetic.

[PhysicalMotion](FieldMatch/PhysicalMotion.lean) still assumes
the tested angular displacement of the descendant. Its abstract
angular expansion has its own measure and evaluation. No general
pointwise identification with the explicit sphere integrand or
derivation of Xu's two-odd-factor motion law (1610–1632) follows.
[PhysicalExpansion](FieldMatch/PhysicalExpansion.lean) requires the
directional Wilson matching, weighted primitive expansion, higher
tensor cuts, polynomial bounds and actual inward product readings.
The shared low-energy readings transfer both actions to the
previous frame hypotheses for every covered probe.

I found no use of the target gap in these constructions.
[MagneticGap](FieldMatch/MagneticGap.lean) supplies the nonzero root,
joint spectral identification and a common positive threshold for
the two vacuum cuts and invariant mass off the origin. The result
concerns one sector including odd states in the quadratic case.
Continuum realization, locality, cyclicity, charge and spin matching,
normalized unit, stress and axial identities, conservation, neutral
exactness, magnetic bounds and Wilson data still need physical
witnesses. This review establishes no lattice limit or result for
general dual Coxeter number.

## Verification boundary

I used `git show`, `git diff --check`, `git cat-file --batch` and
independent Python 3.13.2 checks with `-I -B -W error`. I compared
1,348 distinct modules with frozen source blobs, reconstructed the
two generated parent imports, checked the 83-module matching
closure from AngularGap and verified all 28 direct sources and logs.

The author's `angular1` replay uses the `allfresh` parent. I rehashed
1,269 parent objects against its manifest, compared all 1,350
recorded source and log entries and checked 6,485 distinct theorem
reports. The 28 new logs agree byte for byte with the direct runs.
The 266 matching reports, including 94 new ones, and the joint
endpoint use exactly `propext`, `Classical.choice` and `Quot.sound`.
The 6,219 parent reports use subsets of those three.

| Evidence | SHA-256 |
|---|---|
| Xu manuscript | 8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66 |
| Matching source manifest | d2abdc762dc6101d809ae06fc3ea0b41fe54f93163c17cccb7d3e0aef8f87ea0 |
| Parent inputs | 9ffe194a6945ec11639c35298f9eae103f8d6d7d9083fcb3dcb373d63b6069e0 |
| Parent audit | 45fab8b1b1f62dea831e3387c660b10059b86a992b8bfa1b36474a04cbb44bcf |
| Matching inputs | eb0926c37f5640160a74b609ed9135e01ab574a92cb3970465c8f371fd3981fb |
| Matching audit | 5d93e5e99fc769a6587cc644f08dfbcb278004cfae4be6ec395159f6d33ef37d |

The [matching driver](FieldMatch/verify_match.py) and
[union driver](FieldMatch/verify_union.py) use Lean 4.19.0,
commit 6caaee842e94, with `-j1 --trust=0`. The local manifest
checks object consistency. It cannot authenticate its own origin.
I did not run a concurrent Lean build or reprove the parent graph.

Signed by OpenAI Codex GPT-6 /root/heat_audit under Li Botao,
28 December 2026 UTC.
