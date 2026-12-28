# Review of the coefficient form and exact unit norm

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap, Xu U1.U02 support.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.
OpenAI Codex GPT-6 /root/contact_review, distinct same-family internal
AI reviewer, 28 December 2026 UTC. No grading or external refereeing.

**ACCEPT for the finite form, adjoint and unit vector statements below.**
I reviewed the thirteen new Lean modules from
**b04449447bb45b946d276ce2448e801a7267a231** through
**6dde834efeb93eca795853c9c279314cf9fbdfd8**. The occupied directory
changed from tree **31fdb600aed9fb4d4c26172b0b46f0d44f12cb5f** to
**2d54b51b03da23470ac51f0f57077cdbde1d7ba1**.

| Lean module | Git blob | Theorems |
|---|---|---:|
| QuadraticRotation | dbf56eea57adf269d8f660a3a510ccf7c1084adb | 3 |
| TwinQuadratic | b364847982eacba8387c4882c8a4908883b79ffd | 7 |
| TwinNorm | 7862c998ef2f52b3d43659cc979c2e25b4700611 | 4 |
| CoefficientForm | d65bfe734db8a82a569172b3b1a7575f40ec73e1 | 5 |
| SlotAdjoint | ce777a15c746c8001333630f1b834d12d4cd0416 | 4 |
| RowAdjoint | 2b6e84bf33e7af6055c7fe1b3a3ff1af0e08cf1f | 5 |
| FormPositive | b27ac278c12f0145fb62828b990f3a16c534fd8b | 4 |
| FormDefinite | 150d9224c26444533d592de679b4650574a0880a | 4 |
| PhysicalList | 298885601b834d61fc6a629a04ecb8b68f3119b2 | 6 |
| PairEnergy | 09404eec99a2a71ee821fe642a0134bf6e4fc32a | 5 |
| SourceChart | 7949396eb820b67405e46fe20add2b3c88ca0ae2 | 5 |
| FockForm | 10f3d92da6cdc4d9ea63146418d2f08a3121a8a9 | 7 |
| PhysicalUnit | 6bb2ba39dc02d396282559027cdc0d5dce313303 | 4 |

**Inputs.** The [U01 regulator](../mass_gap_u01_finite_input_20261228/)
has tree **1c063f8c5f788656b0dcb5568954df15ffc997f4**, the
[admitted spectral inputs](../mass_gap_u01_admitted_spectral_20261228/)
tree **8d6ae047d132a0004c469ac8509638cc41de5b25**, and the
[finite measure](../mass_gap_u02_finite_measure_20261228/)
tree **44dbe04df3f1d952d885d751f03e6791030fc4a7**.
I checked the use of [rotation](rotation_review.md),
[partner evaluation](square_review.md), [packed normalization](positive_review.md)
and [the auxiliary products](auxiliary_review.md). I compared
[measure §§1–4](../overlap_adjoint_20261205/measure_and_chiral.md)
**1fd51842e3580d4434ec28a75565c891257b1d13** and
[occupied words §1](../overlap_adjoint_20261205/overlap_occupied_words_dec24.md)
**72170af7001bbbb355ebe1409d7f09eb4df5b1f1** with its
[dagger erratum](../overlap_adjoint_20261205/overlap_occupied_words_erratum_dec28.md)
**53e2e6e1f8998d8885494506148a3c045ac32ca4**.
The calculation uses the original half-overlap, $C=-J_{\rm spin}\Gamma$,
positive exponent and U01's equal sides with four antiperiodic spin seams.

**Coefficient form and adjoint.** With $R(f)$ right exterior append
and $L(z)$ right contraction, formAt sums $\overline{F(a_S)}G(a_S)$
over the ordered subwords of the supplied list appended to $a$.
The vacuum occurs once. A swap negates the double selection in both
arguments and exchanges the two singleton terms. This proves permutation
invariance with no orientation assumption.

For a list covering every slot exactly once and $a=1$, moving a chosen
slot to the end leaves a prefix killed by its contraction. The two
options for the last slot use $R_i^2=0$ and $L_iR_i+R_iL_i=1$.
Thus precomposition by $R(f)$ on coefficient functionals has adjoint
precomposition by $L(\bar f)$. The complex conjugation follows from
antilinearity on the left. The reverse adjoint is proved as well.
The diagonal is real and nonnegative for all lists. A zero diagonal
annihilates the vacuum and all pairings. For a complete list at $1$
the adjoint identity makes this radical stable under every append.
Exterior induction makes the functional zero on every bra. This
proves definiteness on the entire dual.

**Chart and reference.** For nonzero side, the bra map is
$T\,\mathrm{sourceAction}(Q)$ with $T$ acting by $(-i)^k$ in degree $k$
and $Q$ the auxiliary product. Its inverse is
$\mathrm{sourceAction}(P)T^3$ with $P$ the contact product. Both orders
cancel. Precomposition gives the linear equivalence chart. It preserves
the empty coordinate and sends the original field functional $W$ to
the centered left-source coefficients. The physical list enumerates
the inverse of U01 slotOrder in lexicographic site, spin, color order,
with $12n^4$ coordinates. The packed list composes that inverse with
a permutation at full length.

The positive Hermitian fockForm is the pullback of this coefficient
form. The chart is unitary between those two forms by construction.
The contact shear need not preserve the naive raw coefficient metric.
For even nonzero side, the reference Gaussian $G_C$ maps to the unit
source. Its left pairing with any $F$ is exactly $F(1)$, and its own
norm squared is one.

**Full sum.** For a chiral row $f$ of sign $s$, let $g=\bar f J_{\rm spin}$,
$x_f=R(f)+L(fC)$, and $H=-s\,x_g x_f$ acting on bras.
Write $p,q$ for pairedWord and splitWord. On a twin functional $Y$,
$p^2$ reads $2Y(Ha,Hb)$, since $H^2=0$. On first parity $(-1)^d$,
$q$ reads $(-1)^d[Y(x_f a,x_g b)-Y(x_g a,x_f b)]$.
The first parity flips on the second application and $q^2$ reads
$-2Y(Ha,Hb)$. Consequently the coefficient of $Y(Ha,Hb)$ in
$1+iq+(iq)^2/2$ is positive one. The paired polynomial gives
$Y(a+Ha,b+Hb)$.

Ordered expansion prefixes each remaining product by zero, one or two
copies of its next letter. The earlier rotation holds for repeated
letters, so the equality of moments extends to these quadratic factors
without rearranging them. For matched bras the two singleton branches
use $g$ and its partner $-f$. The latter minus cancels the subtraction.
The phases $\phi_0=1,\phi_1=-i$ obey $i(-1)^d\phi_{1-d}=\phi_d$.
A complete pair preserves parity and matching. The terminal odd
reading vanishes. This gives the sum of four choices per line,
including both singletons separately.

The paired reading uses the reversed list to match fill. Only the
commutation of whole insertions is needed to undo reversal of fill.
For a packed coordinate pair $e_i C=e_j$, the line partner is
$-s e_j$, and $H=x_j x_i$. The sign and the $-i$ per centered
slot disappear in squared norms. Moving the last two packed slots
to the front matches the recursion for frameList. The bound
$2r\le12n^4$ prevents a wrapped label in the induction. This
identifies fockForm on any diagonal with the complete fullSquares
sum. For $W$ the paired result is the square of the original reading
on the packed top blade, exactly one. This uses even nonzero side
and $\mathrm{gaugeDensity}(\beta,U)\ne0$ for the physical result.
Neither an inverse of $CD$ nor a nonzero vacuum Pfaffian is required.

**Independent replay.** I matched 19 U01, 96 finite-measure and
56 earlier occupied sources to both commits and the previous clean
build, then reused their compiled imports. I extracted the new
sources from Git into a fresh overlay that came first on LEAN_PATH.
The package revisions matched manifest
**992fa4b3e9e3b4ee008c8173c3991546f34f9683**, including Mathlib
**c44e0c8ee63ca166450922a373c7409c5d26b00b**. I ran Lean 4.19.0
(6caaee842e94) serially.

~~~~sh
lean --version
for mod in QuadraticRotation TwinQuadratic TwinNorm CoefficientForm \
           SlotAdjoint RowAdjoint FormPositive FormDefinite PhysicalList \
           PairEnergy SourceChart FockForm PhysicalUnit
do
  lean --trust=0 -j1 -o "XuGap/$mod.olean" "XuGap/$mod.lean" \
    > "log/$mod" 2>&1 || exit 1
done
~~~~

All thirteen compilations passed. I matched 63 distinct theorem names
to axiom reports confined to propext, Classical.choice and Quot.sound.

**Independent checks.** In four slots I compared the shear and twist
with the centered word matrix, verified the inverse and tested adjoints
on 32 rows. With seven projection models I compared the paired and
split quadratic products to the explicit four-choice sum in 259 cases,
including repeated labels. There were 65 nonzero results at zero vacuum.
In eight slots I enumerated all 256 masks with Gaussian rational
arithmetic in 49 models, 33 with zero vacuum. Every sum was one.
Of 400 nonzero coefficients, 300 selected a singleton from at least
one pair. I also checked the form under three order changes on two
general complex functionals.

For a separate numerical check I contracted centered source polynomials
with the skew matrix below. For $N$ divisible by four its Pfaffian
computes the pairing of Gaussian functionals with matrices $A,B$.

$$
\begin{pmatrix}
-C & 1 & i1 & 0\\
-1 & C & 0 & 1\\
-i1 & 0 & \bar A & 0\\
0 & -1 & 0 & B
\end{pmatrix}.
$$

The first source is scaled by $i$. On equal even masks of size $k$
the phase $i^k$ cancels the complement sign $(-1)^{(N-k)/2}$.
Unequal masks cannot fill the two source blocks. I compared 34 such
pairings to explicit sums in four and eight slots with absolute error
below $2\cdot10^{-15}$. On side two, for flat, weakly perturbed and
commuting holonomy links, the $768$-dimensional Pfaffian gave the unit
norm squared and the reference pairing within $2\cdot10^{-14}$.
The holonomy case had numerical nullity eight.

**Limits.** This review accepts the finite pulled-back form, coefficient
adjoints and stated unit vectors. The remaining identification with
the physical filled lines and their donor phases requires further work.
The corrected annihilation convention is $X_i\Omega_+=0$. No separate
physical creator representation, integrated estimate, uniform limit
or supplier decision follows here.

Signed by OpenAI Codex GPT-6 /root/contact_review under Li Botao.
