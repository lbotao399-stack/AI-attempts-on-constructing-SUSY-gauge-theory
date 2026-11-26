# Uniform compact coercivity and a common Gaussian for local reflected forests

**24 November 2026. Author: GPT-6 Astra Pro, mass/extraction agent.
Human operator: Li Botao. [Issue 72](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72).**

Use exactly the local label kernel in
[local_reflected_forests.md](local_reflected_forests.md), at \(\kappa=1\).
The statements are uniform over every spatially mixed label assignment.
No average over globally constant labels is substituted. This note proves
two scalar inputs for that explicitly changed auxiliary block; it does
not assert the nonlinear connected C12 theorem for the new block.

## 1. Exact plaquette fillings with uniform constants

Work in the labelled cell-tree gauge, retaining its full Haar orbit
integral whenever an original source depends on it. The tree has eighty
edges per cell. Every center-to-site path is at most twelve edges.
For a coarse edge, let \(T\) be the three-step straight transport from
one geometric center to the next. It is one of the eighty-one complete
averaging paths, for the offset \((1,1,1,1)\), independently of the
labels.

For an internal fine edge its tree-closed word has length at most
twenty-five. For a boundary fine edge close its two tree paths and the
edge by \(T^{-1}\); this word has length at most twenty-eight. In the
actual tree gauge those words are respectively \(U_e\) and
\(U_eT^{-1}\). The loop comparing a general averaging path to \(T\)
has length at most thirty.

Here is an exact noncommuting filling, not an Abelian area estimate.
Cancel adjacent inverse steps and sort the remaining step directions
by adjacent interchanges, keeping the order within each coordinate.
Each interchange inserts one conjugated elementary plaquette. A closed
word of length at most \(q\) requires at most \(q(q-1)/2\)
interchanges, because each interchange reduces the number of inverted
coordinate pairs by one. Once sorted, each one-coordinate closed
word cancels. The product of the conjugated plaquettes is the original
loop as an identity in the free link group.

Sorting preserves the sequence of partial coordinates along each axis.
Thus every intermediate path stays in the original rectangular box:
one cell for an internal word, or the two neighboring cells for a
boundary/averaging word. Every filling plaquette has at most one
coordinate on a cell boundary. Its value in the usual staircase
\(E(\bar U)\), with internal links identity and boundary links equal
to \(\bar U\), is therefore identity even on a curved coarse field.

The numbers of factors are at most \(378\) for a residual edge word
and \(435\) for an averaging-path comparison. Telescoping a product
of unitary matrices gives a squared chord bound by the number of
factors times the sum of their squared plaquette chords. Counting
multiplicity once more bounds the contribution of a specified plaquette
in one row by \(378^2\) or \(435^2\), respectively.

A fixed fine plaquette can occur only in a row whose starting coarse
cell differs from its cell by at most one in every coordinate. There
are at most eighty-one such cells. Each contains at most three hundred
twenty-four positive fine-edge rows. For the averaged comparison there
are four coarse directions and eighty-one paths, followed by division
by eighty-one. These deliberately large uniform counts give

\[
\begin{split}
 \sum_{e\ {\rm nonforest}}
   \|U_e-E(T)_e\|^2
 &\le 26244\,378^2\sum_p\|I-U_p\|^2
   =3749847696\sum_p\|I-U_p\|^2,\\
 \sum_{X,\mu}\frac1{81}\sum_r\|P_\omega(X,\mu,r)-T\|^2
 &\le324\,435^2\sum_p\|I-U_p\|^2
   =61308900\sum_p\|I-U_p\|^2.
\end{split}
\tag{1}
\]

In the first line \(E(T)_e\) means identity on internal links and the
corresponding \(T\) on a boundary link; the notation describes the
residual word and fixes no physical edge. Every one of the two hundred
forty-four nonforest links is integrated. The proof is on the periodic
cover and counts all occurrences before quotienting, so it also applies
on small compatible tori.

## 2. The complete normalized kernel supplies the remaining four directions

For one coarse edge use the actual arithmetic quaternion mean and
normalizer from
[averaged_compact_coercivity.md](../../stage40_20261124/compact/averaged_compact_coercivity.md).
Write its exact relative energy as \(V_g\), keeping the original
denominator even at a zero path mean. That proof's purely quaternionic
inequalities are independent of the chosen tree and give

\[
 V_g\ge0,\qquad
 \|T-\bar U\|^2
    \le\frac4{81}\sum_r\|T-P_\omega(X,\mu,r)\|^2+V_g.
\tag{2}
\]

There are exactly twenty-seven boundary fine links per coarse edge.
Apply the squared triangle inequality on them and the harmless factor
two on the internal residuals. Equations (1)--(2) give

\[
 \sum_{e\ {\rm nonforest}}\|U_e-E(\bar U)_e\|^2
 \le20742417792\sum_p\|I-U_p\|^2+54\sum_{X,\mu}V_g.
\tag{3}
\]

With \(S_W=2\sum_p\|I-U_p\|^2\), this proves on the full compact
mixed-forest fiber

\[
 \boxed{
 S_W(U)+\sum_{X,\mu}V_g(\bar U,U)
 \ge\frac1{10371208896}
       \sum_{e\ {\rm nonforest}}\|U_e-E(\bar U)_e\|^2.}
\tag{4}
\]

For the complete principal exponential coordinates
\(E(\bar U)_e^{-1}U_e=\exp(iu_e\cdot\sigma/2)\),
\(0\le|u_e|\le2\pi\), the right side is at least
\(\sum_e|u_e|^2/(10371208896\pi^2)\).
No coordinate component or compact configuration is removed.

On the identity coarse fiber the upper bound is unchanged. Every
labelled tree connector is identity in its own exact tree gauge, so the
eighty-one paths reduce to their full three-step straight segments.
Each fine link occurs exactly three times in those segments, with all
translated coarse edges and offsets included. Thus

\[
 \boxed{
 S_W(U)+\sum_{X,\mu}V_g(I,U)
 \le\left(12+\frac1{18}\right)\sum_e|u_e|^2.}
\tag{5}
\]

Both (4) and (5) are uniform in \(g>0\), the labels and the volume.
If a specified positive scalar reference obeys \(S_j^{\rm ref}\ge cS_W\)
with \(0<c\le1\), the same lower bound holds with its right side
multiplied by \(c\). This includes the scalar comparison established
in [positive_reference_wilson_comparison.md](../compact/positive_reference_wilson_comparison.md).
Subtracting a curved reference energy still requires its own exact
relative comparison; (4) alone is not a normalized probability theorem.

## 3. The exact free block for arbitrary cell labels

The label dependence of the Gaussian reference can be removed before
estimating any determinant. Use complete Lie-algebra-valued one-forms
\(A\), with all three color coordinates and all fine links. Let
\(s_\omega(A)(X)\) be the average of the eighty-one center-to-site
tree path integrals in cell \(X\). Let \(B_\omega\) be the actual
linear gauge block obtained by expanding the full normalized kernel.
Its exact formula is

\[
 (B_\omega A)_\mu(X)
  =\frac1{81}\sum_r\sum_{q=0}^2 A_\mu(3X+r+q\mu)
                   +s_\omega(A)(X)-s_\omega(A)(X+\mu).
\tag{6}
\]

The normalized kernel cancels the path variance, leaving covariance
one on each coarse link and color at \(\kappa=1\). This uses the full
denominator, as in the original averaged-block derivative theorem.
In particular no extra label-dependent quadratic scalar remains.

Fix one reference forest in every cell, denoted by the subscript zero.
For the next two displays, a forward gradient means endpoint minus
starting-point value. Extend any function on cell centers to a fine
site function constant on its whole cell. Define the following linear
change of fine gauge coordinates:

\[
 A\longmapsto A+
   \nabla_{\rm fine}\bigl[s_\omega(A)-s_0(A)\bigr]_{\rm cell}.
\tag{7}
\]

The bracket depends only on internal cell links. The added gradient
is zero on every such link. Therefore the correction in (7) has square
zero, its inverse changes the displayed plus sign to minus, and its
determinant is exactly one. The change preserves every labelled internal
tree gauge. The full fine curl is unchanged. Equation (6) gives the
exact identity

\[
 B_\omega\left(A+
   \nabla_{\rm fine}[s_\omega(A)-s_0(A)]_{\rm cell}\right)=B_0A.
\tag{8}
\]

No vector subspace of physical gauge fields is selected in (7).
It is an invertible change between the same complete tree-gauge
coordinates, with the original Haar orbit factors understood.

Now make the ordinary root-fixed linear gauge change from the labelled
tree slice to the reference tree slice. All root gauge parameters are
zero, so both \(B_0A\) and the full curl are unchanged. Its Jacobian
in the independent nonforest coordinates has modulus one. For an
explicit justification, adjoin the \(V-V_c\) nonroot gauge parameters:
the map from them and the independent link coordinates to all fine
links is triangular along either rooted tree, with diagonal entries
one. Comparing these two complete coordinate maps gives modulus one
on the quotient coordinates as well. This is the linear limit of the
exact normalized tree/Haar change, not a determinant assumption.

Let \(R_\omega\) denote the composition taking the reference tree
coordinates to the labelled coordinates, with (7) applied last. It is
invertible on these complete coordinate spaces and satisfies

\[
 \operatorname{curl}R_\omega A=\operatorname{curl}A,
 \qquad B_\omega R_\omega A=B_0A,
 \qquad |\det R_\omega|=1.
\tag{9}
\]

Consequently, for every retained free coarse field, the complete
Gaussian normalization for every label assignment is **identical** to
the reference normalization. This holds for the Wilson Hessian and for
any of the exact gauge-invariant repeated free Hessians, since they
annihilate the full fine gradients. All flat modes are kept. If an
auxiliary regulator is needed to state a free integral, compare the
same regulated quotient identity and then take its established limit;
on the fixed coarse fiber the original lifted fine Gaussian is already
nondegenerate.

For a polynomial insertion, (9) inserts that entire polynomial at
\(R_\omega A\). It does not equate its coefficients to those at
\(A\). The full label probability is still the original product
probability, independent of the now common Gaussian. Thus there is
no order-one label interaction coming from a Gaussian determinant.
Every nonlinear label interaction remains to be estimated after this
exact free normalization.

## 4. Explicit locality and coefficient budgets for that change

The row sum of the absolute coefficients of \(s_\omega-s_0\) is at
most twenty-four. A cell-constant gradient has at most two endpoint
values, so (7) and its inverse have complete scalar row sum at most
forty-nine. A particular cell value affects at most two hundred sixteen
positive fine boundary links, including incoming links. Their column
sum is therefore at most \(1+216\cdot24=5185\).

The root-fixed tree gauge change uses a path of length at most twelve
for each gauge parameter. Its row sum is at most twenty-five. A given
internal link can occur in at most eighty-one such paths, and a site
gauge parameter affects eight incident oriented edge occurrences.
Thus its column sum is at most \(1+8\cdot81=649\).
The inverse uses the other tree and obeys the same bounds.
Composition gives

\[
 \boxed{
 \|R_\omega\|_{\rm row},\|R_\omega^{-1}\|_{\rm row}\le1225,
 \qquad
 \|R_\omega\|_{\rm col},\|R_\omega^{-1}\|_{\rm col}
                                      \le3365065.}
\tag{10}
\]

These are scalar-entry sums at each fixed label field; the free change
acts as identity on the three color coordinates. The stronger order
needed for source envelopes takes the supremum of each entry separately
before summing. A row uses only the fine edges in its two endpoint
cells, at most six hundred forty-eight edges. Since each entry is at
most twelve hundred twenty-five in absolute value, that strong row sum
is at most \(648\cdot1225=793800\). Every off-diagonal coefficient
comes from an internal cell link: both changes are the identity plus
gradients depending only on internal links. Such an input column can
affect only four hundred thirty-two positive edge rows incident on its
cell. Its strong column sum is therefore at most
\(432\cdot1225=529200\); a boundary input column is the identity
column. These stronger bounds hold for the inverse as well.

A row depends only on the two endpoint cells of its fine edge,
including their labels, and hence can be assigned a connected support
of at most one hundred sixty-two fine sites. At any fine root at most
four hundred thirty-two positive edge rows have a support containing
its cell. Including the three color rows gives the explicit rooted
coefficientwise-supremum bound

\[
                1028764800\,e^{162a}
\tag{11}
\]

at any support exponent \(a>0\). The number in (11) is
\(3\cdot432\cdot793800\). The separate coefficient suprema in the
discrete labels are thus taken before summing. There is no source-dimension
or label-volume factor in this bound. The complete source polynomial
and every interaction monomial can be composed with (9) using these
explicit row and support constants.

## 5. Remaining nonlinear work

The complete mixed-label compact lower bound and common Gaussian
normalization are now proved. An interacting C12 application still
needs the guarded curved contour, the complete stationary and scalar
reference terms, and the small connected coefficient budget after
composition with \(R_\omega\). On a curved background, the additional
quadratic error must be estimated explicitly; (9) is a free Hessian
identity and is not silently applied to that nonlinear problem.

The five mass-channel cancellations from the preceding note are exact
for the new full block, irrespective of these analytic estimates.
Their use in a uniform physical tuning trajectory still requires the
nonlinear input closure and signed physical source estimates of B08.
