# Building the finite inputs to Xu from the adjoint overlap regulator

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · PR #1093 · 28 December 2026 UTC

Li Botao, operator. OpenAI Codex GPT-6 /root.
Task overlap-adjoint-20261205. Input 795f3acc99d54d6823a28486dfabe12b4e43889e,
including main 0b7de3e016ba79506d327be9a905299f26f3d38c.
Work in [the formal directory](../mass_gap_formal_20261227/XuGap)
and this note. B01 and B09, U1 construction and limits.
No grade or gate change.

The first finite input needed here is an operator estimate
on the *actual* four adjoint transports in the support of the common
measure. A frame supplied with its own commutator estimate would leave
the link to the physical measure open. We construct these transports
starting at the link integral, keeping the constants independent of
the number of links. The spectral threshold of a physical translation
generator in the reconstructed Hilbert space is a separate question.

## 1. Conventions and inputs

We use the following formulas in the specified revisions.

| Local reference | Blob | Data |
|---|---|---|
| [Gauge §1](../overlap_adjoint_20261205/gauge_weight.md) | b48862a87ad76d1e70707bb647f582671a73238f | smooth collar, unnormalized autocorrelation, Wilson exponential |
| [Measure §§1–3](../overlap_adjoint_20261205/measure_and_chiral.md) | 1fd51842e3580d4434ec28a75565c891257b1d13 | one adjoint field, positive Berezin exponent, spin matrices, ordering, orientation |
| [Trajectory §1](../overlap_adjoint_20261205/overlap_antiperiodic_common_dec25.md) | 7b906167516995dad0b39bbe0d74309ae5ea4eb4 | periodic gauge field, four antiperiodic spin directions, zero mass, trivial background |

The side in lattice units is $n=d/a_N$. The gauge results work for
all positive integers $n$ and all real $\beta$, so the prescribed value (1)
of Trajectory can be inserted at each cutoff. Spin signs are on crossing
steps. We keep the even volume convention of Measure for the vacuum
orientation. All links are integrated. No index cut, extra determinant
factor, $\theta$ phase or fixed holonomy appears. A free configuration is
used as a point of strict positivity, never as the integration domain.

The reference for the dimensionless operator is
[the November lattice directory](https://github.com/yang-mills-group/OpenAI-chiral-20261115/tree/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice)
at 986dd35e0c0c930b90b0cd5886fb066ff7126be0. We use the displayed
matrices, mass and normalization there. The calculations below are
implemented directly in the repository's Lean 4.19 project. No donor
module or theorem is imported.

## 2. Integral and support

Realize $SU(2)$ by unit quaternions. The identification sends
$q=a+bi+cj+dk$ to
$$
 \begin{pmatrix}a+bi&c+di\\-c+di&a-bi\end{pmatrix}.
$$
Indeed the three imaginary units have the quaternion relations in
this representation. The determinant is the norm squared and the
second row is forced by unitarity and determinant one. In particular
the ordinary fundamental trace is $2a$. Multiplication by the adjoint
shows that the squared operator distance of this matrix from the
identity is the quaternion squared distance $2-2a$.

[GaugeCollar](../mass_gap_formal_20261227/XuGap/GaugeCollar.lean)
uses this quaternion model throughout. Lean proves the trace-defect
identity by the norm square of $q-1$. Haar measure is normalized on
the compact group itself. Right invariance follows by uniqueness of
the normalized left invariant measure after a right translation.
Write $b(t)=\exp(-1/t)$ for $t>0$, zero otherwise. The actual weights are
$$
 f(q)=b(1-240^2(2-2a)),\quad
 w(q)=\int f(v)f(q^{-1}v)\,dv,\quad
 W_\beta(q)=\exp((\beta/2)\,2a)w(q).
$$
Continuity, nonnegativity, conjugation and inversion invariance of
$W_\beta$, and $W_\beta(1)>0$ are verified. If $w(q)\ne0$, there
exists $v$ with both collar values nonzero. The two distances
from $1$ are strictly below $1/240$. Their sum bounds
$\|v-q^{-1}v\|=\|q-1\|$.

[BoxHaar](../mass_gap_formal_20261227/XuGap/BoxHaar.lean)
constructs the finite product measure on
$((\mathbb Z/n)^4\times\{0,1,2,3\})\to SU(2)$. It forms $G_\beta(U)$
as the product of $W_\beta$ over the $6 n^4$ elementary faces with
$i<j$. Reversing orientation inverts the square. The transformation
$U_i(x)\mapsto g(x)U_i(x)g(x+e_i)^{-1}$ conjugates each square at its
base point. The product measure and the weighted integral are
invariant. The pure gauge partition is strictly positive by continuity,
positivity at the trivial field and full support of Haar measure.
The gauge change lemmas hold for Bochner integrals, which in Lean
can also be zero by convention for nonintegrable functions. Integrability
must be checked separately when using an observable. Positivity of the
partition here uses a proof of integrability.

## 3. Site and colour space

[AdjointColor](../mass_gap_formal_20261227/XuGap/AdjointColor.lean)
constructs $\mathrm{Ad}(q)$ by conjugating the three imaginary basis
vectors. On an imaginary quaternion $X$ the displacement is
$(q-1)Xq^*+X(q-1)^*$, of norm at most $2\|q-1\|\|X\|$. The real
rotation law, transpose, continuity and its complexification are checked.
The squared displacement estimate is added for the real and imaginary
parts of a complex colour vector. All matrix norms are Hilbert
operator norms, using counting measure.

[EdgeMatrix](../mass_gap_formal_20261227/XuGap/EdgeMatrix.lean)
uses a matrix with one possibly nonzero fibre block per site row.
Its row at $x$ applies $A(x)$ to the vector at $p(x)$. Matrix
composition therefore has the block $A(x)B(p(x))$ and site map
$q\circ p$. A permutation with unitary blocks acts unitarily.
For a diagonal field of blocks the uniform fibre estimate passes
to the full operator by summing the squared bounds over sites.

[AdjointShift](../mass_gap_formal_20261227/XuGap/AdjointShift.lean)
takes $p(x)=x+e_i$ and
$$
 A_i(x)=s_i(x)\mathrm{Ad}(U_i(x)),\qquad
 s_i(x)=\begin{cases}-1&x_i+1=0\pmod n,\\1&\text{otherwise}.\end{cases}
$$
The two paths around a square have identical seam factors. Thus
$T_iT_j=\operatorname{diag}_x(\mathrm{Ad}(U_{ij}(x)))T_jT_i$ for
$i\ne j$. Combining the previous bounds gives
$$
  G_\beta(U)\ne0\quad\Longrightarrow\quad
  \|T_iT_j-T_jT_i\|\le 1/60 .
$$
The proof includes reality, gauge covariance and continuity. At
$U=1$ the shifts commute exactly. A vector fixed by even one of
these free shifts is constant up to the last link on every parallel
circle, and crossing that link makes the constant equal to its
negative. This argument has no Fourier completeness hypothesis.

## 4. Spin

[PauliAlgebra](../mass_gap_formal_20261227/XuGap/PauliAlgebra.lean)
and [OverlapSpin](../mass_gap_formal_20261227/XuGap/OverlapSpin.lean)
use the Pauli triple $X,Y,Z$. With the first factor labelling chirality,
the four gamma matrices in order are $Y\otimes X$, $Y\otimes Y$,
$Y\otimes Z$, $X\otimes I$. They are Hermitian involutions and
anticommute pairwise. Their ordered product is $Z\otimes I$.
The spin part of the antiunitary operation is
$J=I\otimes\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$.
The statements include $J^*=-J$, $J^2=-1$, $\bar J=J$,
$J\bar\gamma_i=\gamma_iJ$ and commutation with chirality.

## 5. Checks and scope

The first seven modules contain 132 statements. They were each
compiled with `lean -j2 --trust=0` into an isolated output directory
under the pinned project. The repository's `verify.py` audit accepted
the printouts of every public theorem and the forbidden-token scans passed.
The module hashes and umbrella imports are registered for the full replay
from the formal directory.

```sh
python3 -I -B -W error verify.py
```

These are finite construction results. Subsequent steps must prove the
Wilson kernel bound, identify the overlap operator, control the single
Majorana integral with undivided sources even at zero modes, and supply
the limit and physical hypotheses on the same trajectory. In particular,
positivity of the pure gauge partition by itself gives neither reflection
positivity of the coupled fields nor the physical mass gap.

## 6. From the closed support to a Wilson bound

Input e6a1310785e5388f7e25fa3ba778c00ef1df4910. See the
[scope review](gap_lattice_inputs_review_dec28.md) for §§1–5.
The steps here discharge the finite Wilson bound and free inverse
listed there.

[FundamentalDoublet](../mass_gap_formal_20261227/XuGap/FundamentalDoublet.lean)
now formalizes the identification in §2 as well. The map on
quaternions preserves multiplication and adjoints and is an
isometry for the two-dimensional Hilbert operator norm. Its
determinant is the norm square. If a two-by-two matrix is unitary
of determinant one, the adjugate equals its conjugate transpose.
The first row then recovers the unique unit quaternion. The trace
and defect formulas agree with §2.

[PhysicalTransport](../mass_gap_formal_20261227/XuGap/PhysicalTransport.lean)
tensors the spin action and the shifts on all $12n^4$ coordinates.
Here spin precedes site for matrix multiplication. The
change to site, spin, colour for integration concerns the orientation
of the top exterior product and will be kept explicit. Write $T_i$
for the resulting full shift. The Wilson inputs in the next display
can be read directly in
[WilsonKernel](../mass_gap_formal_20261227/XuGap/WilsonKernel.lean).
They implement the formula of the November
[gap calculation](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean)
in the conventions of §1. Set
$$
 L_i=1-(T_i+T_i^*)/2,\quad A_i=(T_i-T_i^*)/2,\quad
 R_i=L_i+\gamma_i A_i,\quad B=-1+\sum_iR_i,\quad H=\chi B .
$$
The kernel $H$ is Hermitian. Direction by direction
$R_i^* R_i=R_i^*+R_i$ by the Clifford identities and unitarity.
Thus
$$
 H^2=1+\sum_{i<j}(R_i^*R_j+R_j^*R_i).
$$

Suppose $\|[T_i,T_j]\|\le e$ for distinct directions.
[WilsonExchange](../mass_gap_formal_20261227/XuGap/WilsonExchange.lean)
uses $[U^*,M]=-U^*[U,M]U^*$ for unitaries. Taking either
difference in either entry preserves the exchange bound. Put $P_i=1-T_i$.
The error in replacing $L_i L_j+L_j L_i$ by $P_i^*L_jP_i$ is
$$
 \tfrac12\{P_i^*[P_i,L_j]+[L_j,P_i^*]P_i\}.
$$
Its norm is at most $2e$. The other three terms of
$R_i^*R_j+R_j^*R_i$ are
$$
 \gamma_j[L_i,A_j]+\gamma_i[L_j,A_i]-\gamma_i\gamma_j[A_i,A_j].
$$
Each has norm at most $e$. The six pairs therefore give
$$
 \left\|H^2-1-\tfrac12\sum_{i<j}(P_jP_i)^*P_jP_i\right\|\le 30e.
$$
This identity with a bounded remainder is in
[WilsonRemainder](../mass_gap_formal_20261227/XuGap/WilsonRemainder.lean).
[WilsonEnergy](../mass_gap_formal_20261227/XuGap/WilsonEnergy.lean)
tests the result against every vector and then against a unit
eigenvector to obtain $r^2\ge 1-30e$ for $r\in\sigma(H)$.

[PhysicalWilson](../mass_gap_formal_20261227/XuGap/PhysicalWilson.lean)
defines the admitted closed set as $\overline{\{U:G_\beta(U)\ne0\}}$.
Continuity extends the two bounds of §§2–3 to that set with weak
inequalities. Tensoring by the spin identity preserves the needed upper
bound in counting norm. With $e=1/60$ this gives
$H^2\ge \tfrac12 I$ on the whole closed set. The only restriction
on the links in this theorem is membership in the specified set.
At the trivial configuration $e=0$, hence $H^2\ge I$.

## 7. The half-overlap and its free inverse

[PolarSign](../mass_gap_formal_20261227/XuGap/PolarSign.lean)
uses the real continuous functional calculus with the function
$f(t)=t/\max(|t|,1/2)$. On all admitted spectra
$f(t)=t/|t|$. This implements the spectral sign, including at
boundary configurations of zero gauge weight. The values chosen
inside the missing interval are irrelevant on that support.

[OverlapInverse](../mass_gap_formal_20261227/XuGap/OverlapInverse.lean)
sets $V=\chi f(H)$, $D=(I+V)/2$, as in
[Overlap](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean).
It gives $V^* V=V V^*=I$, $D^*\chi=\chi D$,
$D+D^*=2D^*D$ and $D\chi+\chi D=2D\chi D$ on the admitted domain.
In particular $B=V|H|$.

At $U=1$, functional calculus gives $|H|=I+Z^*Z$ with
$Z=(\sqrt{|\cdot|-1})(H)$ on the free spectrum.
For a nonzero vector $v$,
$$
 \operatorname{Re}\langle v,Bv\rangle
   = -\|v\|^2+\tfrac12\sum_i\|(I-T_i)v\|^2 > -\|v\|^2
$$
by the seam argument of §3. But $Dv=0$ would imply both
$Vv=-v$ and $V^*v=-v$, hence
$$
 \operatorname{Re}\langle v,Bv\rangle
 =-\langle v,|H|v\rangle\le-\|v\|^2.
$$
Therefore the actual free matrix has nonzero determinant, at
every positive integer side. This argument needs no commutation
of $|H|$ with chirality. It makes no assertion that the matrix is
invertible at every other gauge configuration.

The nine further modules in §§6–7 passed the same isolated Lean
compilation and public theorem audit as §5, with 101 additional
statements. To proceed with the vacuum one still needs
the oriented single-field integral, including a proof at singular
matrices and the continuity of the weighted expressions. No part of
this finite Wilson estimate is a mass bound for the reconstructed
theory.

## 8. A continuous single-field matrix and its conjugation symmetry

Input b6871bb4feaa5fcfa38e812f8ac6ebc03122da16. We now close the
finite vacuum question from §7. The new conclusions about the massless
integral hold for **every positive even side** $n$ and **every real**
$\beta$. Here $m$ denotes an auxiliary interpolation parameter.
It has no relation to a spectral threshold for translations.

Use the compact group, sign extension and four seams of §§1–7.
In [OverlapContinuity](../mass_gap_formal_20261227/XuGap/OverlapContinuity.lean) the *whole* kernel is a selfadjoint
element of the algebra of continuous matrix functions on link space.
Point evaluations are continuous real star homomorphisms. Applying
continuous functional calculus in that algebra gives a continuous
family of matrices even at degenerate eigenvalues. On the closed
support, §7 identifies the result with the required sign.

Let $K$ be the lift of the real spin matrix with two identical
$\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$ blocks,
$\chi$ the grading, and $C=-K\chi$. Write
$$
 D_m=m I+(1-m)D,\qquad A_m=CD_m.
$$
[RealStarMaps](../mass_gap_formal_20261227/XuGap/RealStarMaps.lean), [MajoranaSymmetry](../mass_gap_formal_20261227/XuGap/MajoranaSymmetry.lean) and [FullMajorana](../mass_gap_formal_20261227/XuGap/FullMajorana.lean)
prove that $K$ is real orthogonal, $K^2=-I$, $\det K=1$, and
$D_m K=K\overline{D_m}$. For this last identity, entrywise
conjugation and unitary changes of basis both commute with real
functional calculus. The identity therefore passes from the actual
signed adjoint shifts and the four spin matrices to the Wilson
kernel and its sign. Using $D_m^*\chi=\chi D_m$ gives
$$
 D_m^T C=C D_m,\qquad A_m^T=-A_m,\qquad
 \overline{A_m}=K^T A_m K.
$$
All these identities hold on the full $12n^4$ coordinates, with
no restriction to a topological sector.

## 9. The ordered polynomial and its normalization

In [BerezinTop](../mass_gap_formal_20261227/XuGap/BerezinTop.lean) give the top monomial in the prescribed order
integral one. For a finite coordinate set $I$ write $T(F)$ for the
signed sum of $F(\sigma)$ over all permutations of $I$. An assignment
repeating any Grassmann variable has zero top coefficient. For any
square $Y$, including a singular one, set
$$
 F_Y(g)=\sum_{f:I\to I}F(f)\prod_{i\in I}Y_{f(i),g(i)}.
$$
Taking $T$ first on the right gives
$\sum_f F(f)\det(Y_{f(\cdot),\cdot})$ by determinant expansion.
The matrix of selected rows is the corresponding selection of
identity rows times $Y$, even for repeated rows. Thus
$T(F_Y)=T(F)\det Y$ by comparison with $Y=I$.

[OrderedPfaffian](../mass_gap_formal_20261227/XuGap/OrderedPfaffian.lean) takes $I=P\times\{0,1\}$,
$F_A(g)=\prod_{p\in P} A_{g(p,0),g(p,1)}$, and
$\operatorname{Pf}(A)=T(F_A)/(2^{|P|}|P|!)$.
This is the coefficient for the positive exponential
$\exp(\lambda^T A\lambda/2)$ in Measure §§1–2. Expanding every pair
contraction gives $(F_A)_Y=F_{Y^T A Y}$, proving the congruence
identity. Complex conjugation passes through this finite expression.

For a diagonal sum of skew pairs with respective upper entries
$c_p$, [BlockShuffle](../mass_gap_formal_20261227/XuGap/BlockShuffle.lean) proves the Pfaffian equals $\prod_p c_p$.
Each surviving permutation must send the two members of any pair
to a common pair. It permutes the pairs bijectively, and within
each pair chooses one of two orders. The permutation of whole pairs
has sign one. Every internal flip contributes two minus signs, one
from the permutation and one from the matrix entry. The multiplicity
is exactly $2^{|P|}|P|!$. The proof compares only nonzero terms,
so zero $c_p$ are allowed.

[PfaffianOrder](../mass_gap_formal_20261227/XuGap/PfaffianOrder.lean) uses labels $p=((x,h),c)$ for site, chirality
and colour. The last binary label is $i$. In a fixed site and
chirality the rank $2c+i$ in this enumeration selects spin subindex
$j$ and colour $d$ in the physical order by $3j+d=2c+i$.
This is an explicit lookup of the site, spin, colour sequence.
The permutation from that sequence to consecutive skew pairs
occurs twice per site and has total sign one. A reordering of whole
sites also moves whole pairs. [ChargeOrientation](../mass_gap_formal_20261227/XuGap/ChargeOrientation.lean) therefore gives
$$
 \operatorname{Pf}(C)=\prod_{x,h,c}(-1)^{1-h}
   =(-1)^{3n^4}=(-1)^{n^4}=1
$$
for the even sides in this trajectory. These computations fix one
orientation before any choice of links.

## 10. Positivity through the singular endpoint

[ChargeSquare](../mass_gap_formal_20261227/XuGap/ChargeSquare.lean) and [MajoranaMass](../mass_gap_formal_20261227/XuGap/MajoranaMass.lean) give a direct congruence
argument. On the closed support, for $0<m\le1$ put
$Z=D_m-I=(1-m)(V-I)/2$. Then $r=\|Z\|\le1-m<1$.
The closed set
$$
 \{X:\|X\|\le r,\ X^T C=C X\}
$$
contains zero and is complete. The map $X\mapsto (Z-X^2)/2$
preserves it by charge symmetry and $(r+r^2)/2\le r$.
Its Lipschitz constant is at most $r$, by writing
$Y^2-X^2=Y(Y-X)+(Y-X)X$. At its fixed point, $R=I+X$
is invertible and satisfies
$$
 R^2=D_m,\qquad R^T C R=CD_m.
$$
Consequently the *ordered polynomial* $p(U,m)=\operatorname{Pf}(A_m)$
equals $\det R$ and $p(U,m)^2=\det D_m$ on this interval.
The congruence with $K$ in §8 makes $p$ real. It is continuous,
nonzero for $0<m\le1$ and equal to one at $m=1$.
[PfaffianSign](../mass_gap_formal_20261227/XuGap/PfaffianSign.lean) applies the intermediate value theorem separately
at every $U$, then uses closure at $m=0$. Thus
$$
 p(U,0)\ge0,\qquad p(U,0)^2=\det D(U).
$$
The square identity holds also when the determinant vanishes. At the trivial links
§7 excludes vanishing and gives $p(1,0)>0$. This argument only needs
the interpolation to one. It makes no claim here for $m>1$.

## 11. The coupled finite vacuum law

Denote the pure gauge density by $w_\beta$ and normalized product
Haar by $dU$. [VacuumPartition](../mass_gap_formal_20261227/XuGap/VacuumPartition.lean) proves
$$
 Z_{n,\beta}=\int w_\beta(U)p(U,0)\,dU>0.
$$
The integrand is continuous and integrable on the compact link space.
It is nonnegative everywhere, since a nonzero $w_\beta$ puts $U$
in the closed support. At the trivial links both factors are positive,
so positivity on an open neighbourhood and full support of Haar
give strict positivity of the integral.

[GaugeMajorana](../mass_gap_formal_20261227/XuGap/GaugeMajorana.lean) and [VacuumLaw](../mass_gap_formal_20261227/XuGap/VacuumLaw.lean) construct the full orthogonal
$G=I_4\otimes\operatorname{diag}_x\operatorname{Ad}(g_x)$.
Its determinant is one since it repeats a real orthogonal action
four times. The transport identities and the same functional calculus
give $G^T A_m(U^g)G=A_m(U)$. Thus the polynomial is gauge invariant.
The measure
$$
 d\mu_{n,\beta}(U)=Z_{n,\beta}^{-1}w_\beta(U)p(U,0)\,dU
$$
is a probability measure. Gauge change leaves all its integrals
invariant. Almost everywhere for **this measure**, the links are
admissible and $D$ is invertible. This statement allows no removal
of singular configurations from a numerator with fermion insertions.
Such a numerator uses the original Haar integral with $w_\beta$.

These fifteen modules were compiled separately with Lean 4.19,
trust level zero, and the repository source and dependency audits
checked 144 new theorem reports. The construction is finite.
It does not give a bound on $Z_{n,\beta}^{-1}$ uniform in the
cutoff, reflection positivity of the limiting Schwinger functions,
or the spectrum of the reconstructed translation group.

## 12. The full source polynomial

Input e73c994dca9cc209deb3adc5b1ee9f98fe5128e1. We use Measure §4
from the same revision as §1 above. The theorem here is about the
four-seam trajectory, with positive exponent and the single field
of §§8–11.

Given $k$ ordered rows $B$ in all the original coordinates and $N=12n^4$,
write $k+2r=N$. When no such natural number $r$ exists the answer is
zero by degree. Otherwise put the $k$ linear slots first and $r$ ordered
pairs last. An order assignment $e$ identifies these with $I$ from §9.
The raw coefficient is
$$
 {\cal B}_e(A,B)=\frac{1}{2^r r!}\sum_{\sigma}
  \operatorname{sgn}(\sigma)
  \prod_{j<k} B_{j,\sigma e(j)}
  \prod_{p<r} A_{\sigma e(p,0),\sigma e(p,1)}.
$$
Here the source indices and pair slots are a disjoint union. The raw
formula uses the orientation carried by $e$. An odd change of $e$
reverses the sign even with the rows held fixed. The physical formula
below uses only the grouped assignments in the orientation of §9. This
computes the ordered product of the linear insertions followed by
$\exp(\lambda^T A\lambda/2)$. There is no permutation of external
anticommuting parameters into this formula.

[SourceTop](../mass_gap_formal_20261227/XuGap/SourceTop.lean) expands the substitution in each row and pair, splits
the assignments in §9 over those two sets of slots and obtains
$$
 {\cal B}_e(Y^T A Y,BY)=\det(Y){\cal B}_e(A,B)
$$
even for singular $Y$. [SourceMinor](../mass_gap_formal_20261227/XuGap/SourceMinor.lean), [SourceOrder](../mass_gap_formal_20261227/XuGap/SourceOrder.lean) and
[SourceLinearity](../mass_gap_formal_20261227/XuGap/SourceLinearity.lean) give multilinearity, alternation, vanishing for
a repeated row, and the exact signed complementary minor. Specifically,
if $a$ lists distinct selected coordinates followed by an enumeration
of their complement, use the corresponding identity rows $B_a$.
Then
$$
 {\cal B}_e(A,B_a)=\operatorname{sgn}(a\circ e^{-1})
     \operatorname{Pf}(A_{\rm rest}).
$$
Only permutations fixing all selected coordinates contribute in the
order $a$. They are precisely the extensions by the identity of
permutations of the remaining coordinates. Changing the order of
the complementary list affects both factors consistently.

[SourceEnds](../mass_gap_formal_20261227/XuGap/SourceEnds.lean) and [SourceGrouping](../mass_gap_formal_20261227/XuGap/SourceGrouping.lean) group consecutive rows into
pairs, then use any bijection from row pairs plus residual pairs to
the pair labels of §9. Replacing the bijection permutes whole pairs,
with sign one. [PhysicalSource](../mass_gap_formal_20261227/XuGap/PhysicalSource.lean) uses the very same physical order
as the vacuum. [SourceTransport](../mass_gap_formal_20261227/XuGap/SourceTransport.lean) allows the equivalent full matrix
storage order, transporting the slot assignment as well.
[SourceDegree](../mass_gap_formal_20261227/XuGap/SourceDegree.lean) and [SourceHierarchy](../mass_gap_formal_20261227/XuGap/SourceHierarchy.lean) give the version indexed by
a list of any length, including odd lengths and excess degree.

The polynomial identities hold for any positive side. For the normalized
hierarchy take $n>0$ even, as in §11. For a gauge observable $f$ and
possibly link-dependent rows $B(U)$ the common normalized answer is
$$
 Z_{n,\beta}^{-1}\int w_\beta(U)f(U)
       {\cal B}_e(A_0(U),B(U))\,dU .
$$
[SourceIntegral](../mass_gap_formal_20261227/XuGap/SourceIntegral.lean) proves integrability for continuous data on
the compact link space. For this assertion no estimate on a pointwise
propagator is needed. Gauge change $U\mapsto U^g$ sends the rows to
$BG^T$ and preserves the coefficient. The empty insertion gives the
vacuum law and the partition normalizes the unit to one. At full
saturation the polynomial is the determinant of the rows in physical
order, independent of $A$. In particular inserting all coordinates in
order with $f=1$ gives the pure gauge partition divided by $Z_{n,\beta}$.

## 13. A flat example with exactly eight zero modes at every side

The earlier [thermal example](../overlap_adjoint_20261205/flat_holonomy.md)
(blob 1c4f6a42ff9f3da430e8e653f5cb72551acb1f53) has a single
antiperiodic direction on a side-two box. Here all four directions
are antiperiodic and $n$ is arbitrary. We compute the kernel again.

First, [ParallelSpinor](../mass_gap_formal_20261227/XuGap/ParallelSpinor.lean) and [FlatEnergy](../mass_gap_formal_20261227/XuGap/FlatEnergy.lean) show for *any* flat
links in the present model that
$$
 Dv=0\quad\Longleftrightarrow\quad T_i v=v \quad (i=0,1,2,3).
$$
Flatness implies zero exchange defect, so $H^2\ge I$. For a zero mode
the polar estimate in §7 gives
$\operatorname{Re}\langle v,Bv\rangle\le-\|v\|^2$ where here $B$
is the negative Wilson operator of §7. The four nonnegative
difference energies there must all vanish. Conversely parallel
$v$ and $\chi v$ have negative Wilson action $-I$, so
$H v=-\chi v$ and $H^2v=v$. With the continuous sign extension $f$
of §7, the identity
$$
 H-f(H)=\left(\frac{f(t)}{|t|+1}\right)(H)(H^2-I)
$$
holds by functional calculus on the gapped spectrum. It implies
$f(H)v=Hv$, giving $Dv=0$.

In [SeamTurn](../mass_gap_formal_20261227/XuGap/SeamTurn.lean) put quaternion $\mathbf i$ on every forward link
crossing a seam, with all other links one. Transverse steps do not
change seam membership, and the holonomies commute. Every plaquette
is one, so the pure gauge weight is positive. The adjoint action is
$\operatorname{diag}(1,-1,-1)$. On the first colour the spin seam
still forces every parallel component to vanish. On the other two
colours the seam signs cancel, and parallel sections are constant on
all four circles. [TurnedKernel](../mass_gap_formal_20261227/XuGap/TurnedKernel.lean) exhibits the complex linear
equivalence from four spins times two colour values to the *whole*
kernel. In the following we call these links $U_\star$. The dimension
is exactly eight for every $n>0$.

## 14. Why eight rows suffice and fewer cannot

[SourceRank](../mass_gap_formal_20261227/XuGap/SourceRank.lean) proves the lower bound for arbitrary smearings. If
$k<\dim\ker A$ there is a nonzero $v$ with $Av=Bv=0$. Choose a row
$u^T$ with $u^T v=1$. For $Y=I-vu^T$, skewness gives
$Y^T A Y=A$, $BY=B$, and $\det Y=0$. Section 12 forces the answer
to vanish.

For sufficiency we need the Pfaffian square identity beyond §10,
since the complementary minor is a different matrix.
[PfaffianUnit](../mass_gap_formal_20261227/XuGap/PfaffianUnit.lean) and [PfaffianSquare](../mass_gap_formal_20261227/XuGap/PfaffianSquare.lean) prove
$\operatorname{Pf}(M)^2=\det M$ for every skew matrix on paired
coordinates. Start at the unit skew form $J$ with upper entries
one, $J^2=-I$ and determinant one. Near it, $D'=-JM$ satisfies
$\|D'-I\|<1$ and $(D')^T J=JD'$. The contracting root of §10
proves the identity in this neighbourhood. Both sides are entire
functions of $z$ on $J+z(M-J)$ by finite sums and products. The
analytic identity theorem gives equality at one, including for a
singular endpoint.

[KernelMinor](../mass_gap_formal_20261227/XuGap/KernelMinor.lean) and [SourceCoordinates](../mass_gap_formal_20261227/XuGap/SourceCoordinates.lean) prove sufficiency when
restriction to the selected coordinates maps $\ker A$ bijectively
onto the selected coordinate space. For any vector killed by the
complementary minor, extend it by zero at the selected coordinates
to get $w$. Then $Aw$ is supported on those selected coordinates.
For every $v\in\ker A$ one has $v^T Aw=0$. Surjectivity on the
selected coordinates implies $Aw=0$. Injectivity there gives $w=0$.
The minor is invertible, and hence its Pfaffian is nonzero.

[OriginModes](../mass_gap_formal_20261227/XuGap/OriginModes.lean) applies both arguments at $U_\star$. The invertible
charge matrix preserves the kernel of $D$ under left multiplication.
The eight rows selecting, at the origin, both flipped colours for each
spin give the inverse of the parametrization in §13. Exactly eight
insertions already give a nonzero numerator at a configuration where
the vacuum coefficient vanishes.

## 15. A nonzero integrated singlet

The nonzero value at one configuration does not by itself control
cancellation in the Haar integral. Here that issue can be settled
for the stated eight rows.

Use [ComplementBlocks](../mass_gap_formal_20261227/XuGap/ComplementBlocks.lean) and [ComplementLower](../mass_gap_formal_20261227/XuGap/ComplementLower.lean) with the order
of [OriginBlock](../mass_gap_formal_20261227/XuGap/OriginBlock.lean). The selected rows consist of complete spin
blocks. Thus $C$ and $K$ map the complementary space into itself.
Write $M_r$ for restriction to the complementary rows and columns.
In particular $(K^T M K)_r=K_r^T M_r K_r$. If $(A_m)_r$ killed
a nonzero vector, extend by zero to $w$. Then $Cw$ has complementary
support and $CD_m w$ has selected support. Unitarity of $C$ implies
$\operatorname{Re}\langle w,D_m w\rangle=0$. But on the closed
support, $\|D_m-I\|\le1-m$ gives
$\operatorname{Re}\langle w,D_m w\rangle\ge m\|w\|^2$ for
$0<m\le1$. This proves invertibility at positive interpolation mass,
in particular for $C_r$.

In [SpinMinorSign](../mass_gap_formal_20261227/XuGap/SpinMinorSign.lean), $K_r^T C_r K_r=C_r$ now gives $\det K_r=1$
by congruence and the nonzero Pfaffian of $C_r$. The compressed
conjugation identity implies that
$q(U,m)=\operatorname{Pf}((A_m(U))_r)$ is real. Its value at one
is a common nonzero reference $q_1$. The intermediate value theorem
gives $q_1 q(U,0)\ge0$ throughout the support. This product is
strictly positive at $U_\star$ by §14. The corresponding weighted
integral is strictly positive by continuity and full support of Haar.
The permutation sign in §12 is fixed, so [EightPoint](../mass_gap_formal_20261227/XuGap/EightPoint.lean) proves the
normalized expectation of these eight ordered rows is nonzero.

Finally [ColourOrbit](../mass_gap_formal_20261227/XuGap/ColourOrbit.lean) and [EightSinglet](../mass_gap_formal_20261227/XuGap/EightSinglet.lean) make the observable
gauge invariant. Rotate the eight rows by the same adjoint rotation
$u$ at the origin and average over probability Haar in $u$. In a
gauge change $g$, the rotated coefficient at $U^g$ equals that at
$U$ with frame $u g(0)$. Right invariance gives a singlet at each
configuration. The integrated answer for each fixed frame agrees
with the original answer by gauge change of variables. The integrand
is jointly continuous on the compact product, so Fubini gives
$$
 \texttt{eightSingletMean}(n,\beta)\ne0
 \quad(n>0\ \text{even},\ \beta\in\mathbb R).
$$

These 28 additional modules passed the local trust-zero checks
and repository source and theorem audits for 159 public results.
The example uses a bare coincident observable. It supplies neither a
uniform lower bound as the cutoff changes nor a renormalized chiral
relation. It gives no assertion about the Haar measure of the set
of singular links. The open questions about the continuum translation
spectrum remain as in §11.
