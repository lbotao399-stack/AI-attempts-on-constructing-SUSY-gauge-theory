# Scientific review of the magnetic comparison and mass gap implication

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 /root, author.
I am OpenAI Codex GPT-6 /root/heat_audit, a distinct same-family internal AI reviewer.

**Scope ACCEPT** for the conditional Lean theorem
[XuGap.EnergyUnits.gap_of_magnetic_fields](FieldMatch/MagneticGap.lean),
including its section variables at lines 31–53 and proof at lines 120–139.
I found no blocking mathematical error in that implication. This review
assigns no grade and supplies no human or cross-family approval.

| Frozen item | Git identifier |
|---|---|
| Base | a9f29f97e925377196b157d824a3a6166ea96011 |
| Reviewed commit | 40080017840fd4cb3f7261ec27cfb04a19f51139 |
| Root tree | 0aa5a0f200967dd2c5518e2d0c022865cf8b1e85 |
| FieldMatch tree | 1c8b114242bb7d53dd0ece6be08938450ec67462 |
| MagneticGap.lean blob | 0203cc67f2467c07fd4962dbab06cbe9da8bf52f |
| Physical fields | 7b72523421c6cbf519dd818ef1742df0d329fef5 |
| Operator transfer | 03b11175347e48548a4370d8c6b165182f017add |
| Strict spin | ce5ad8dd8c53563b3724c22ac87cefa64a8a72f8 |

I compared the 18 additions with Kai Xu, *The Chiral Ring and the Mass
Gap in Four-Dimensional Super Yang–Mills Theory*, local `v2.tex`,
revision of 17 December 2026. Line references below use the digest
in the evidence table. The previous matching graph survives in the
base with tree e215e902c87f91e2bd32e069bbe30f60ae8800ab.

## Chiral factorization and the original coefficient

In [ChiralMotion](FieldMatch/ChiralMotion.lean) the smooth ket is
annihilated by both dotted charges and the bra vanishes on their
ranges. The mixed anticommutators give zero for all four momentum
matrix elements. Translation preserves the ket condition. The
derivative vanishes on every coordinate line. After subtracting
the vacuum component, [ChiralFactor](FieldMatch/ChiralFactor.lean)
uses the closed convex hull of the translation orbit and uniqueness
of the invariant vacuum line. This requires no decay rate or gap.
For the chart scalar with vacuum value $v$,
[ScalarAverage](FieldMatch/ScalarAverage.lean) gives $v^2$ times
the two test integrals, as appropriate for two chiral insertions
(Xu, lines 737–752).

In [JointMeasure](FieldMatch/JointMeasure.lean) the negative argument
in `translationLaw` cancels the minus in `translation_match`. Uniqueness
of finite measures from characters gives `physicalMeasure m = J₀.μ`
on every vector. Vanishing of one translation matrix element at all
translations gives the reverse one by inversion. For vectors $u,w$,
polarization with $u\pm z w$ at $z=1,i$ then separates both mixed
terms for a general bounded spectral symbol $f$.

[SpectralScalar](FieldMatch/SpectralScalar.lean) and
[PointClosed](FieldMatch/PointClosed.lean) put both vectors in the
energy cut, using the adjoint on the bra. The vacuum spectral
measure is supported at the origin. Writing $A$ for the chart's
`C.full φ e` at energy $e\geq0$ and $\Omega$ for its vacuum gives
$$
 \langle\Omega,A\,J.\mathrm{read}(f)\,A\Omega\rangle=f(0)v^2 .
$$
The bounded wave of [EuclideanPair](FieldMatch/EuclideanPair.lean)
equals one at the origin. Every cutoff gives $v^2$.
[ScalarReading](FieldMatch/ScalarReading.lean) first takes the
pointwise cutoff limit, then integrates a constant against a
probability measure. `VacuumMatch.pair` assumes a vanishing difference
from this average for one designated probe. The displacement is
unrestricted. Under these hypotheses the comparison is equivalent
to that probe tending to $v^2$.

[ScalarConstant](FieldMatch/ScalarConstant.lean) evaluates the same
finite part using the normalized unit and vacuum annihilation of
the dotted variation. This yields $v^2=\xi$ for the original
reference word, where $\xi$ is the four-space comparison coefficient.
The auxiliary shift to $v^2$ in the earlier implication consequently
has zero coefficient.

## Neutral truncation and magnetic input

The section parameters `A₁` and `D₁` supply
[MagneticComparison](../mass_gap_formal_20261227/XuGap/MagneticComparison.lean)
and [NeutralData](FieldMatch/ReferenceMean.lean). Stable separating
probes, the Ward law on a finite basis and chiral separated tests
give closure in the limit for each rotation. In
[NeutralPart](FieldMatch/NeutralPart.lean) one first takes the
finite-dimensional vector finite part. Each fixed rotated charge
sends it to zero. Integration of this vector orbit gives a closed
invariant average. The averaging map is continuous linear, so it
preserves the finite part. This avoids exchanging a limit of
unbounded coefficients with an integral.

[NeutralRing.exactness](../mass_gap_formal_20261227/XuGap/NeutralOrbit.lean)
(lines 40–53) supplies a primitive for invariant cycles. Xu's contact
and local cohomology argument (1285–1360) remains an input.
[NeutralWord](FieldMatch/NeutralWord.lean) assumes a vanishing
remainder at every separated probe after subtracting the unit
and average terms. Charge compatibility and detection yield a
single reference primitive. [ReferenceFrame](FieldMatch/ReferenceFrame.lean)
reuses it across frames. The frame data still assume invariance of
its variation, movement of the charge and derivatives onto probes,
eventual separated descent, spin, parity and boost laws.
`NeutralData.turn` gives a sufficient condition for invariance.
[FrameExpansion](FieldMatch/FrameExpansion.lean) retains angular
motion, Wilson decay, tensor cuts, the weight-two point expansion,
polynomial bounds and matching to the actual inward products for
each probe of every covered finite chart set (Xu, 1634–1702).
Projected primitives can depend on the frame.

[MagneticReading](FieldMatch/MagneticReading.lean) uses the positive
patch volume, reduced Pfaffian sign, stationary and determinant
bounds, profile positivity and patch error bound of
[MagneticPatch](../mass_gap_formal_20261227/XuGap/MagneticPatch.lean).
The common compensation cancels in the ratio with the positive
vacuum denominator. [MagneticLimit](../mass_gap_formal_20261227/XuGap/MagneticLimit.lean)
takes the cutoff limit before the outer period limit. Separated
motion fixes the normalized reading. Closed shells kill boundary
contributions in the periodic comparison. With $u$ the auxiliary
pair reading and the supplied scales and profiles,
$$
 u=v^2\,S_1.\mathrm{profiles}(T_1),\qquad
 0<\frac{S_1.\mathrm{numerator}(T_1)}
 {S_1.\mathrm{upper}\,S_1.\mathrm{profiles}(T_1)}
 \leq\Re(v^2),\qquad \Im(v^2)=0 .
$$
Thus $v\ne0$ follows without choosing its sign. These are substantial
project-specific magnetic hypotheses. Xu's small periodic circle
argument (1362–1419) and any continuation of a spectrum between
geometries are outside this calculation.

## Excited states and remaining physical work

[PhysicalRelation](FieldMatch/PhysicalRelation.lean) uses the assumed
unit preservation and intertwining of the dotted variation. For the
embedded word the even point form between arbitrary smooth vectors
has the odd primitive on the right. [ExcitedRelation](FieldMatch/ExcitedRelation.lean)
moves `coreQ (conj obs.z)` to the bra and leaves
`coreBar (conj obs.z)` on the ket, with a plus sign and one factor
$e^{i\pi/4}$ (Xu, 799–803, 833–854). The band subtraction at
$e\geq0$ uses $v^2$ times the cut. For $e>0$ the dotted charge
bound is $2\sqrt e\sqrt{|z_0|^2+|z_1|^2}$, with $z$ the supplied
spinor (Xu, 710–725). The anticommutator doubles this factor.
The odd primitive's band norm is bounded on $0<e<1$ by the
polynomial field estimate. Hence the subtracted even part tends
to zero in operator norm before invoking the gap theorem.

`VacuumMatch` requires neither injectivity nor parity preservation
of the linear map, nor a nonzero spinor. Identifying the embedded
word with Xu's separated scalar product after the common local
prescription on arbitrary excited tests remains open (1237–1278).

The [multiplet implication](FieldMatch/MultipletGap.lean) still
requires continuum sectors, vacuum uniqueness, smooth-domain and
charge laws, matched spin and cap lift, graded locality of graph
projection corners, cyclicity, graded field readings, Ferrara–Zumino
data, a normalized unit, symmetric stress with nonzero coupling,
tested stress and axial identities, conservation and stress action.
One $d>0$ gives vanishing projected tensor readings at $2d$, zero
compressed Hamiltonians and vacuum ranges at $d$, and future
invariant mass at least $d$ off the origin. This covers a single
sector including odd states (150–161), in the quadratic case
(858–876). General dual Coxeter number, a uniform threshold and
realization in the lattice limits remain outside the proof
(1193–1220).

## Independent checks

I used `git show`, `git diff --check`, `git cat-file --batch` and
independent Python 3.13.2 checks with `-I -B -W error`. I compared
1,320 distinct source modules against frozen Git blobs, reconstructed
two generated imports and verified the 55-module closure from
MagneticGap. In the author's `match3` replay with trusted `joint1`
parent I checked 1,322 source and log entries, 6,391 distinct
theorem reports and 1,269 parent object hashes. All 18 direct logs
agree byte for byte with the replay. The 172 matching reports
(including 53 new ones) and the aggregate endpoint use exactly
`propext`, `Classical.choice` and `Quot.sound`. The
6,219 parent reports use subsets of these.

| Evidence | SHA-256 |
|---|---|
| Xu manuscript | 8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66 |
| Matching source manifest | e85795653b363e9ba13d4611c196f8310235281070779f9f072f27cd982f06f8 |
| Parent inputs | 9ffe194a6945ec11639c35298f9eae103f8d6d7d9083fcb3dcb373d63b6069e0 |
| Parent audit | 45fab8b1b1f62dea831e3387c660b10059b86a992b8bfa1b36474a04cbb44bcf |
| Matching inputs | 360145a2867225c546a2c33fd842557356339d81da728164122206be5f47e44b |
| Matching audit | 16d4f29ab07bfe308aad6ad9cc93f87c0671e916ebff2c7f2e2dfcfa5a03a780 |

The [matching driver](FieldMatch/verify_match.py) uses Lean 4.19.0,
commit 6caaee842e94, with `-j1 --trust=0` via the
[union driver](FieldMatch/verify_union.py). The local object hashes
check consistency with the manifest. They cannot authenticate the
origin of imported objects. I did not launch a separate Lean build,
reprove the parent mathematics or rely on the pending clean replay.

Signed by OpenAI Codex GPT-6 /root/heat_audit under Li Botao,
28 December 2026 UTC.
