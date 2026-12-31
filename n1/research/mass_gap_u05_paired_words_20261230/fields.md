# From the original fields to one heat experiment

[`Strict`](Strict.lean) is the list of hypotheses on a word in
[the ordered leaf](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/054078e2c41532315882e23cc7970c1adfa3d2df/n1/research/lattice_gap_dag_20261229/LatticeDag/Ordered/Bridge.lean#L88-L98).
All its labels lie in $D.G$, the test functions are inside the
box, their supports have positive coordinate at least $\delta$
and the marks of a word have pairwise separation $\delta>0$.
Form a doubled list by taking the reversed, reflected left word
followed by the right word. The two original words may be the
same. The doubled list still has separated marks.

## Contacts

Use the [field convention](plane.md) with both $X$ and $F$ including
the factor $i$. Put $Y=F-X$. The [filled vacuum](RawSlot.lean)
annihilates $Y$ on the left. The [mixed anticommutator](RawContact.lean)
is $\{X_i,F_j\}=C_{ij}$ including the site and color deltas,
and $\{X_i,X_j\}=0$. For a list $v$ define

$$
 W(\varnothing)=1,\qquad
 W(iv)=Y_i W(v)+(-1)^{|v|} W(v)X_i .
$$

[Moving $X_i$ through the list](WickPull.lean) gives exactly
$\sum_{j=0}^{|v|-1}(-1)^j C_{i v_j} W(v\setminus j)$ in
addition to the final term. Here deletion is by position.
It follows that $W$ reads the ordered monomial of
[the existing recursion](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/054078e2c41532315882e23cc7970c1adfa3d2df/n1/research/lattice_gap_dag_20261229/LatticeDag/Ordered/Bridge.lean#L23-L43)
using $F$. On the left vacuum only the last term of the defining
recursion survives. Moving $X_i$ back to the front cancels its sign.
[`contact_reading`](WickOrder.lean) extends by linearity to **any**
observable polynomial and **any** right factor $T$,

$$
  \langle\Omega|\operatorname{order}(P)(F)T|\Omega\rangle
       =\langle\Omega|P(X)T|\Omega\rangle.
$$

Ordering is not multiplicative in general. For two generators at
the same site the missing term can already be a nonzero scalar.
[`order_product`](Separate.lean) proves multiplicativity on the
noncommutative spans on disjoint sites. This restriction concerns
fermion slots. There is no independence assumption on the link
coefficients.

## Stencils and links

Let $d$ bound the label dimensions in the donor's doubled units.
For a site $x$, [`patch`](Patch.lean) includes all integer displacements
of size at most $d$ in each coordinate, reduced on the torus.
The proof keeps track of **both ends** of every link.

* The [clover](CloverBox.lean) uses a conservative four-step box.
  Each covariant difference adds one step. The [spin](SpinBox.lean)
  and [color](ColorBox.lean) proofs carry the transported factors
  through either endpoint. The [polynomial proof](PolynomialBox.lean)
  uses the dimension bound to control the whole word.
* A derivative of the test vanishes outside the support of the test.
  [`stencil`](Stencil.lean) joins the boxes centered at sampled
  support points. The derivative index in the coefficient sum adds
  no spatial displacement. For a fixed finite list there is one
  dimension bound and eventually [every displacement](Spacing.lean)
  in those boxes has physical norm at most $\delta/8$.
* The half-spacing shift also has norm at most $\delta/8$ eventually.
  [`stencil_position`](Enlarged.lean) puts the full stencil within
  $\delta/4$ of the original support, without wrapping through a
  boundary. Thus different marks have disjoint stencils.
  [`stencil_right` and `stencil_left`](StencilHalf.lean) place
  the right fields in the upper half and the reflected fields
  in the lower half.

For each shifted mark, [`beforeOrder`](Unordered.lean) uses exactly
the smeared renormalized polynomial minus the scalar in $D$.
[`packet`](Deletion.lean) takes the product of the individually
ordered marks used by `wordO`. [The separation proof](ContactPacket.lean) shows that it
also equals the order of the entire product on all sufficiently
fine lattices, pointwise in the links. [`same_ket`](SameKet.lean)
then applies the contact identity, retaining the order of the fields
and the entire ket. This is why no residual contact comparison is
assumed for the heat calculation.

## One experiment

Gauge covariance is proved on the smeared polynomial. It starts
with the [transported links and clover](GaugeHop.lean), follows
the [curvature](GaugeCurvature.lean), color and spin differences,
and finishes with the actual renormalization coefficients in
[`gauge_word`](GaugeSmear.lean). Color substitutions on the
generators use the transpose of the adjoint action as dictated
by the row convention. Together with continuity and the stencil
argument this gives [`physical_fine`](StrictFields.lean).

A representation of a polynomial sum need not display its locality
term by term. The proof [freezes](Freeze.lean) links outside the
upper half and [sets lower generators to zero](Crop.lean). Both
operations fix the value of the original local observable. Now its
finite expansion can be read in the signed chart with continuous
interior coefficients. Compactness gives the boundedness in
[`basis_admitted`](AdmitBasis.lean), where the gauge law is checked
on the entire sum. [`assemble_matrix`](MicroscopicGrid.lean)
uses one representation for each right word, shared by its whole
row and column.

The physical coordinate $\mu$ has lattice index $a=\mu-1$ modulo
four. The [link reflection](LinkInvolution.lean) is the site
reflection followed by translation through $-e_a$.
[`one_sign`](OneSign.lean) handles the seam even at coordinate zero.
[`link_slot`](LinkGenerator.lean) gives the reflected spin generator
and [`joined_link`](LinkWord.lean) gives the product in the required
order. There are two coefficient requirements, `covariantAt` and
`GridStar`. For the averaged scalar the latter follows by counting
occurrences of the reflected axis in each derivative index and
[permuting the whole grid](StarNumber.lean).

Concretely the four fields of [`NumberData`](PhysicalHeat.lean) are
the projections `notes`, `reflection`, `scalar` and `mirror` of the
[averaged prescription in #2102](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8a888ab19218a5b403edfe86024dfbc5860cbc37/n1/research/lattice_gap_open_20261230/LatticeOpen/Scalar.lean#L132-L144).
[`averagedNumber`](AveragedCoefficients.lean) spells out its finite
sum. The pinned closure predates that wrapper. It imports
`LatticeDag.OneMap` and uses the four conditions directly.
In particular no `centred` bound is used for the auxiliary matrix.
[`NumberData.experiment`](PhysicalHeat.lean) constructs the common
experiment. The positivity theorem then follows from
[the finite integral](plane.md).
