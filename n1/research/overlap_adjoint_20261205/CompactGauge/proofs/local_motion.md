# The rotation on the joint local columns

## Rank of the actual observations

In a single simple ideal of dimension $d$ take the six clovers
$Y$ and their polar $P$ of [the plane test](planes.md), the
oriented frame $Q$ of the $d-1$ spatial columns $Z$ and the
first spatial column itself as in [the local moments](moments.md).
Use their *joint* limiting curl. The full list has $13+d$
entries. For the octet this is the [21-column test](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/localmotion.md).
The frame is oriented in colour. Its last column therefore
carries the additional determinant character.

For the linear variables the four signed faces on each
increasing plane have private bonds parallel to the first
axis on the opposite side of the square. A different plane
changes that axis or its transverse offset. The additional
12 faces at heights at least two on axis 3 have distinct
private bonds there. Transport to those faces has zero
first variation multiplying the undifferentiated skew part.
A nonzero combination of these rows has nonzero Fourier
polynomial, so its square integral with the inverse
Laplacian is strictly positive. This proves full support
of the face array and of its independent colour copies.

For $d=3$ the first two faces leave the six averages freely
variable, even with both faces fixed. For $d\ge8$ the sole
dependence between $Y$ and $Z$ is
$$
              Y_{12}=(Z_1-Z_2-Z_3+Z_4)/4 .                         \tag{1}
$$
Indeed the fourth 13 face is still available. These exhaust
the simple dimensions by the root count. The induced law
has positive density on the indicated space.

A zero Gram combination $Yv+Pw+Qb+tZ_1$ vanishes throughout
the open maximal-rank set by continuity. Under positive
dilation of the inputs the first and last terms separate
from the others. The support calculation gives $v=0,t=0$,
including in (1). Fix $Z$ of full rank. For $d=3$, both
$Y$ and $-Y$ are available, and every orthonormal three-row
system occurs as the polar, giving $w=0$. For $d\ge8$ fix
$Y_{12}=l e$, $l>0$ with $e$ unit. Flip each of five
orthonormal remaining columns in the complement of $e$.
This kills all but the first component of $w$. Change the
second column $f$ to $f+\lambda e$ keeping the other four
fixed. On the first two coordinates the polar becomes
$$
  ((l+1)^2+\lambda^2)^{-1/2}
        \begin{pmatrix}l+1&\lambda\\-\lambda&l+1\end{pmatrix}.
$$
Its variation kills the first component. Finally $Q$ is
orthogonal, hence $b=0$. In particular a rank restriction
on each realized colour array causes no further null
relation on this list in the measured Gram form.

## The action on coefficients

For one colour the covariance of $Z_1$ with $Y_{12}$ is
$\kappa$ of [the plane integral](planes.md). Against
the clover multiplier the translated positive curl has
even part $\cos^2(k_1/2)\cos^2(k_2/2)$ times the same
Laplacian ratio as in that integral. A reflection outside
12 kills its covariance with every other clover.
Consequently $Z_1-Y_{12}$ is independent of $Y$ and
orthogonal also to $P$. The mixed entry with $Y_{12}$
itself is $d\kappa$, strictly positive.

Write the full Gram form in plane and remaining order
as $\left(\begin{smallmatrix}A&B\\B^T&D\end{smallmatrix}\right)$.
The plane part is the type matrix in [the rank test](planes.md)
times $I_6$, with second diagonal $\min(d,6)/6$.
It is positive by strict radial variance, also for $d=3$.
For the two copies $R$ of the two-form rotation use on
coefficients
$$
 (v,w)\longmapsto (Rv+(R-I)A^{-1}Bw,w).                           \tag{2}
$$
Indeed in the coordinates $v+A^{-1}Bw,w$ the form is
$A\oplus(D-B^T A^{-1}B)$ and the action is $R\oplus I$.
This proves composition and conservation of the polarized
form, with complexification by bilinearity. In particular
$Z_1$ goes to the sum of $Z_1-Y_{12}$ and the rotated
12 clover. The last frame column has no plane projection
by colour reflection, so its character is preserved.
Internal rotations and the permutations of isomorphic
copies intertwine the projection.

Include also the polars on sums of simple ideals, their
restrictions, and the signed image lists. Take the span
of **all** the plane families in the real space of random
colour vectors with inner product the expected dot product.
The same right orthogonal transformation on all six
columns in each independent normalized Gaussian block
preserves the law, and polar formation and row restriction
commute with it. Thus every plane cross matrix is scalar
on the six directions by sign changes and permutations.
Use this rotation on their span and identity on its
orthogonal complement, carrying the residual stencil
labels in their measuring frame. Projection onto this
span is (2) with the inverse on the positive subspace
only. It is defined also in the presence of duplicates
or a square polar. Include the whole finite set of
block choices before restricting lists. Relabeling the
signed stencils transports the projection by the same
isometry. Neither independence of the overlapping
restrictions nor invertibility on their presentations
is required.

For the spin lift with matrix $S$ on fields the column
tests carry $S^{-T}$, since $S^T C S=C$. This preserves
$C^{-1}$ between tests. It acts on both the ordinary
and the corrected equation rows. Polarize the entire
self subtraction before changing basis. By [the
connector table](connectors.md) the only surviving
simple local pair is their mixed contact, with precisely
this spin matrix and Gram form. Its preservation proves
the assertion at every degree in the ordered exponential.
On the Lie centre use the parallel free fields, with no
independent simple colour-frame law.
