# The original finite adjoint-overlap law, with singular sectors and local source identities

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 1093](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1093) · 28 December 2026 UTC

Task overlap-adjoint-20261205, Xu U1.U02. Li Botao, operator.
OpenAI Codex GPT-6 /root, research and implementation.
Input c5af511f21c997b3c49f8d7a2b42ab5b4c9a70c0 includes main
bfb7a921d0057696512c8b93a2c8dcc48c003eb8. Output is this directory.
This is research evidence for separate scope and scoring review.

## Statement and first missing estimate

[OriginalAssembly.lean](OriginalAssembly.lean) proves the following two statements.
The structure on the right is a list of conclusions with all fields filled in.
No other record of hypotheses is passed to the proof.

~~~lean
theorem actualU1_original_finite_law (r : ActualU1FiniteRegulator) : OriginalU02Law r
theorem actualU1_every_finite_stage (s : ActualU1FiniteStages) (j : ℕ) :
    OriginalU02Law (s j) ∧ ∀ q, actualU1CutoffSource s j q =
      rowMean (s j).beta (fun _ => 1)
        (fun U => tupleRows (q.rows (tupleConfig (s j).geometry.n U)))
~~~

The finite input is the repository's [U01 stage](../mass_gap_u01_finite_input_20261228/ActualU1FiniteInput.lean)
(blob 588c1719fb16e80b1738a4a15a249bfc2afac79e) with the [admitted spectral theorem](../mass_gap_u01_admitted_spectral_20261228/ActualU1FiniteWellDefined.lean)
(blob dc3c85ea10ce400aa726e6d0d4a5439c21b43220).
Use the periodic SU(2) gauge fields on the equal-sided even torus,
all four antiperiodic spin axes, the fixed autocorrelation collar,
the full adjoint, zero imposed twist and the literal massless parameter.
There are $N=12n^4$ complex coordinates in the Majorana polynomial.
The statement includes $n=2$. No continuum limit, lower bound on
the spacing or uniform spectral estimate for the massless Dirac operator
is used. The prime scientific question here was whether the **same** literal
matrix regulator had a strictly positive partition function and a
well-defined undivided hierarchy at every rank.

For the next steps the uniform control of the normalized scalar under the
actual tuned interacting RG (U03) and of the **source-weighted** exceptional
events and all-rank replacements (U04) is still needed. See the
[diagnostic criteria](../mass_gap_h1_u1_progress_20261228/rubric.json).
In particular the finite vacuum almost-everywhere result below cannot
discard saturated sectors in a shrinking-cutoff estimate.

## 1. One field space and one orientation

The proof connects U01 to the finite-law part of the [XuGap library](../mass_gap_formal_20261227/XuGap/)
through actual equalities. Its exact imported source list is in [pins.json](pins.json).

* [MatrixLink](MatrixLink.lean), [TupleConfig](TupleConfig.lean) and
  [TuplePlaquette](TuplePlaquette.lean) identify the nested special
  unitary subgroup with unit quaternions, the product Haar probability
  and the entire plaquette weight. The Haar comparison uses surjectivity,
  continuity, left invariance and normalization. [MatrixCollar](MatrixCollar.lean)
  checks the strict bump cutoff, including equality, and the normalization
  inside the convolution. There is no multiplicative discrepancy per face.
* [TupleSite](TupleSite.lean), [TupleColor](TupleColor.lean), [TupleSpin](TupleSpin.lean)
  and [TupleWilson](TupleWilson.lean) identify all wraps, the actual
  real adjoint trace pairing, gamma matrices and the Wilson kernel.
  [TupleOverlap](TupleOverlap.lean) uses U01's spectral evaluation on
  nonzero gauge density $w(U)$. There, $|\lambda(H)|\ge 1/2$ and the
  continuous functional calculus used on the quaternion side equals the
  actual spectral sign, including the endpoints. Thus the half overlap
  $D=(1+\Gamma\,\mathrm{sign}(H))/2$ and $C D_m$, with $D_m=m+(1-m)D$,
  agree under the slot bijection. The weighted comparisons also hold
  where $w=0$. No unweighted identification there is necessary.
* [TupleOrder](TupleOrder.lean), [TupleSplit](TupleSplit.lean) and
  [TupleWord](TupleWord.lean) match the alternating sums term by term.
  The input order is lexicographic site, spin, color. Reversal of the
  three imaginary axes on output has positive total sign over all
  sites and spin components. The rank of the second member of each
  pair stays below $N$, also at both endpoints of the admissible degree
  range. Missing degrees give zero. The left-source convention adds
  precisely $(-1)^{k(k-1)/2}$ as in [TupleVacuum](TupleVacuum.lean).

Write $W(A;B)$ for the ordered top coefficient of the $k$ tested
linear rows $B_i\lambda$ and $\exp(\lambda^T A\lambda/2)$, for the
positive sign and with ordinary **bilinear** transposes. The vacuum
$W(A;\varnothing)$ is the Pfaffian with the fixed order. On $w\ne0$,
for every $0\le m\le1$, it is real nonnegative, its square is
$\det D_m$, and it is strictly positive for $m>0$. The orientation is
fixed from mass one. At zero mass the integrated partition function
is strictly positive by [TuplePartition](TuplePartition.lean), using
the proved AP free-field neighborhood in the finite library.
Consequently the actual vacuum denominator $Z$ is real and nonzero.

[TupleLaw](TupleLaw.lean) and [OriginalSymmetry](OriginalSymmetry.lean)
give the gauge-invariant probability law $w\,W(CD;\varnothing)\,dU/Z$.
The source readout at a fixed stage is

$$
 \frac1Z\int w(U)\,W(CD(U);B(U))\,dU.
$$

Only this single vacuum denominator occurs. The support, signs, and
saturated minors are kept inside the Haar integral. Ordered word
identities are algebraic for arbitrary rows. Statements about their
integrability use representatives continuous on the full configuration
space and agreeing with the tested functions wherever $w\ne0$, as in
[MixedRows](MixedRows.lean). For an arbitrary unmeasurable request,
formal equalities of totalized Bochner integrals carry no claim of
integrability. Field, equation, clover current and curvature trace
rows all have the necessary representatives. [CloverPaths](CloverPaths.lean)
through [MicroscopicSinglets](MicroscopicSinglets.lean) prove the
endpoint transformations, including reversed links, all four clover
leaves, physical-generator normalization and invariance of the ordered
products of mixed microscopic singlets. The source convention is
[Ward §2](../overlap_adjoint_20261205/ward20_current_and_defect.md),
blob b329e53892664337843c780a5750c964309e57af.

## 2. Saturation, flags and contacts

Let $A=CD$ and $d=\dim_{\mathbb C}\ker A=\dim_{\mathbb C}\ker D$.
Here and below statements about the unweighted integrand are on $w\ne0$.

1. [SourceSurjection](SourceSurjection.lean) through
   [SkewSaturation](SkewSaturation.lean) prove an exact criterion.
   A nonzero word requires $k\le N$, $N-k$ even, and $B$ onto.
   In that range choose $BX=1$ and a matrix $R$ of basis columns for
   $\ker B$. In the grouped source and remaining-pair order one has

   $$
     W(A;B)\det[X,R]=\operatorname{Pf}(R^T A R).
   $$

   Hence the additional necessary and sufficient condition is
   nondegeneracy **on the common kernel of the rows**. One cannot in
   general replace this by injectivity of $B$ on $\ker A$.
   At $k=d$ it reduces precisely to bijectivity of that restricted
   map onto the tested coordinates. Lower degrees vanish.
   [OriginalDegree](OriginalDegree.lean) finds a nonzero word at $d$
   even with distinct scaled one-coordinate physical fields.
   The result is pointwise. Neither a measurable moving basis nor a
   single fixed nonvanishing integrated minor is assumed.
2. This witness persists locally by continuity of the weighted word.
   Thus the active set with nullity at most $j$ is open and the exact
   strata are Borel. [SectorReadout](SectorReadout.lean) decomposes
   degree $k$ over $0\le j\le k$. The same module proves that
   the vacuum law is carried by $j=0$. The higher-degree
   readouts continue to contain all their allowed strata.
3. [FiniteFlags](FiniteFlags.lean) through [OriginalFlags](OriginalFlags.lean)
   add a finite depth $h$ of arbitrary measurable complementary choices
   in $[0,1]$, depending on all preceding choices. Write $p_b$ for the
   product of chosen weights along a leaf. For $L=w\,s\,W(A;B)$ with a
   scalar $s$ and gauge-dependent rows having globally continuous representatives
   agreeing on the active set, [MixedReadout](MixedReadout.lean) proves both

   $$
    \frac1Z\sum_{j=0}^k\sum_{b\in\{0,1\}^h}\int_{d=j,\,w\ne0}p_b L
       =\frac1Z\int L,\qquad
    \sum_{j=0}^k\sum_b\int_{d=j,\,w\ne0}|p_b L|=\int |L|.
   $$

   In particular there is no loss proportional to the number of
   branches in the second equality. These are identities before any
   estimate of the bad branches.
4. [PlaquetteFlags](PlaquetteFlags.lean) treats the gauge-invariant
   incident-face chord tests. [FaceMarginal](FaceMarginal.lean)
   proves the single oriented face is Haar under the **bare product**
   measure, also at side two. The first varied link occurs only once.
   For the scalar quaternion component, [HaarArc](HaarArc.lean) and
   [TraceLevels](TraceLevels.lean) use the curve
   $(1-R,2t,2t^2,2t^3)/(1+R)$, $R=t^2+t^4+t^6$.
   After any left translate the fixed-level equation is a nonzero
   polynomial of degree at most six. Fubini and invariance give zero
   Haar mass. [ThresholdSupport](ThresholdSupport.lean) removes ties
   simultaneously for any fixed countable tree of prefix thresholds.
   This does not estimate a neighborhood of a threshold.

The algebraic Schwinger–Dyson identity used throughout is

$$
 W(A;B,u,v^T A)= (u^Tv)\,W(A;B)
 -\sum_i (Bv)_i W(A;B[i\leftarrow u]).
$$

[SourceShear](SourceShear.lean) uses $S=1+tvu^T$,
$\det S=1+t u^Tv$ and $S^TAS=A+t(uv^TA+Avu^T)$.
[MarkedDerivative](MarkedDerivative.lean) through
[OrderedShear](OrderedShear.lean) differentiate the ordered polynomial
at zero, move each marked pair to the front of the paired tail
and check both orientations. The endpoint with no paired tail is
handled as well. No step divides by the field Pfaffian or uses a
propagator.

[EquationVector](EquationVector.lean) sets $v=a\sqrt a\,Cf$,
so $v^TCD=a\sqrt a\,f^TD$. A physical field test is
$u=a^2\sqrt a\,g$. Thus the normalized two-row field/equation
readout is exactly $a^4 g^T C f$. [IntegratedContacts](IntegratedContacts.lean)
and [MixedContacts](MixedContacts.lean) retain the replacement terms
for moving rows and weights. Disjoint site/color support kills a
contact. For multiple equation insertions one must test the actual
earlier row, which need not have the support of its smearing function.

## 3. Index, axial equations and all coincident source terms

Set $P=(1+\Gamma)/2$, $Q=(1-\mathrm{sign}(H))/2$.
Then $P-Q=\Gamma D$, $Y=P+Q-1=\Gamma(1-D)$.
[TwoProjections](TwoProjections.lean) and [DifferenceKernel](DifferenceKernel.lean)
split the kernel of $P-Q$ into the two common eigenspaces of
eigenvalues $1$ and $0$. If their dimensions are $d_+$ and $d_-$,
respectively, [OriginalIndex](OriginalIndex.lean) proves

$$
 d=d_++d_-,\qquad \nu=\operatorname{Tr}Y=d_+-d_- .
$$

[OriginalParity](OriginalParity.lean) proves both dimensions even.
Indeed the kernels of $P+Q$ and $2-P-Q$ are the two common spaces
in reverse order. Left multiplication by the invertible $C\Gamma$
takes the two matrices to the alternating forms $C\Gamma\pm C(1-D)$.
[IndexSector](IndexSector.lean) and [IndexSymmetry](IndexSymmetry.lean)
give a gauge-invariant, locally constant index on the active set.
A nonzero degree-$k$ product requires $|\nu|\le d\le k$.
This argument gives evenness. The separate multiple-of-four question
in [nonabelian_center_index](../overlap_adjoint_20261205/nonabelian_center_index.md)
(blob 2d17682fdcb527df320e3797973cdd1b4a13802c) is outside this proof.

Write $\delta_T$ for the sum of replacing one tested row by its
product with $T$. [OrderedVariation](OrderedVariation.lean) sums the
shear identity by columns and uses antisymmetry to give

$$
 \delta_T W+\frac12\sum_{i,j}(T^TA+AT)_{ij}
     W(A;B,e_i,e_j)=\operatorname{Tr}(T)\,W.
$$

For $T=Y$, $A=CD_m$, [MassBreaking](MassBreaking.lean) and
[OriginalWard](OriginalWard.lean) identify the matrix in parentheses
as $2m C(1-D)\Gamma(1-D)$. At zero mass, if
$B_i\Gamma=z_i B_i$ and $B_i C B_j^T=0$ for every pair, a nonzero
word forces $\sum_i z_i=\nu$ by
[OriginalChiralSelection](OriginalChiralSelection.lean).
The contact hypothesis matters for raw rows.

To treat coincident rows take the doubled form
$\mathcal A=\operatorname{diag}(CD,-C)$ with physical slots first.
Let $J(B,F)$ be the **gauge-weighted** ordered word on this form
with rows $(B_i,F_i)$. [SlotEuler](SlotEuler.lean) proves
$\sum_i W(A;B,e_i,e_i^TA)=(N-k)W(A;B)$.
[AuxiliaryDecoupling](AuxiliaryDecoupling.lean) uses the same sum
on the first copy, calibrates degree $N$ by a determinant, proves
vanishing for excess first-copy degree, and descends by two.
[AuxiliaryUnit](AuxiliaryUnit.lean) checks the actual oriented
$\operatorname{Pf}(-C)=1$. Thus $J(B,0)=w\,W(A;B)$ even at a singular
field. With the appended rows separated by semicolons in the display,
[ContactRecursion](ContactRecursion.lean) gives

$$
\begin{aligned}
 J(B,u,v\,;\,F,g,f)&=J(B,u,v\,;\,F,g,0)-(g^T C f)J(B,F)\\
 &\quad+\sum_i (F_i C f)\,J(B[i\leftarrow u], F[i\leftarrow g]).
\end{aligned}
$$

Put $J_c(B)=J(B,B)$. At degree two this subtracts exactly
$(u^T C v)$ times the weighted vacuum. [ContactTriangular](ContactTriangular.lean)
and [ContactInversion](ContactInversion.lean) prove equality of the
filtered spans, with the discrepancy generated at least two degrees
lower. [CorrectedSectors](CorrectedSectors.lean) retains the threshold
and its witnesses, and proves the charge-sector readout for $J_c$
without a contact hypothesis.

The reason is the exact infinitesimal transformation in
[JointAction](JointAction.lean),

$$
 L=\begin{pmatrix}Y&\Gamma\\ \Gamma D&0\end{pmatrix},\quad
 L^T\mathcal A+\mathcal A L=0,\quad
 \operatorname{Tr}L=\nu,\quad (B,B)L=(B\Gamma,B\Gamma).
$$

[SourceDerivative](SourceDerivative.lean) through
[AxialTransport](AxialTransport.lean) differentiate the ordered
polynomial at moving rows and solve the scalar equation for all
$t\in\mathbb C$, in particular $t=i\alpha$,

$$
 w\,W(A;B e^{tY})=e^{t\nu}w\,W(A;B),\quad
 J_c(B e^{t\Gamma})=e^{t\nu}J_c(B),\quad
 \det(e^{tY})^{-1}=e^{-t\nu}.
$$

[AxialReadout](AxialReadout.lean) keeps the configuration-dependent
factor **inside** the normalized integrals. For a site multiplier $M_f$,
[AxialSiteRotation](AxialSiteRotation.lean) and
[LocalAxialWard](LocalAxialWard.lean) use
$T=\operatorname{diag}(M_f,M_f)L$ in the doubled variation.
The contact rows are $B_i M_f\Gamma$, zero for disjoint site support.
The trace is $\sum_x f(x)\operatorname{tr}_{s,c}Y(x,x)$.
The marked quadratic insertion is kept explicitly and vanishes for
$f=1$. This is a cutoff axial equation. A renormalized continuum
supercurrent, its contact algebra and a vacuum mass gap remain separate
problems.

The written conventions are [measure §§7–8](../overlap_adjoint_20261205/measure_and_chiral.md)
(blob 1fd51842e3580d4434ec28a75565c891257b1d13),
[onsite sources](../overlap_adjoint_20261205/onsite_axial_sources.md)
(blob 39d638ac8608e7137b3beb9999f097246f63d3ce) and
[startup §1](../overlap_adjoint_20261205/overlap_occupied_startup_dec24.md)
(blob 71c4234fcddd2237c65bbe7ace0651e1700e4e4d).
No subsequent multiscale estimate from these papers is an input.

## 4. Reproduction and audit boundary

Use the [formal project's](../mass_gap_formal_20261227/) pinned Lean
4.19.0 and already built package dependencies. From the repository root run

~~~sh
p=n1/research/mass_gap_u02_original_law_20261228
python3 -I -B -W error -u "$p/verify.py" --sources-only
python3 -I -B -W error "$p/test_law.py"
python3 -I -B -W error -u "$p/verify.py"
~~~

The first command checks pins, import order and report rosters. The
last additionally rebuilds into a new temporary tree with trust zero.
It stages the 19 U01 modules, 50 formal library modules and 100 local
modules in order. The expected public and helper report counts are
227, 482 and 483. Each exact declaration roster is compared against
Lean output. The only permitted dependencies in those reports are
propext, Classical.choice and Quot.sound. The combined import file
must compile silently. The dependency packages remain the trusted
pinned toolchain environment. No local research object is read on
the replay path.

The middle command is an independent small-order check by exterior
multiplication, permutation expansions and exact rational linear
algebra. It includes singular examples, both signs in the contact
transform, a negative auxiliary orientation, the local axial
insertion and malformed report tests. The expected count is 817 checks
in 20 groups. This numerical cross-check carries no theorem credit.

The packet does not change the conditional library, the diagnostic
ledger, the construction score, the standalone mass-gap statement
or the eight-point unconditional gate. All U02 results here concern
the literal finite regulator. Credit for any gate requires its own
review against the corresponding complete criterion.
