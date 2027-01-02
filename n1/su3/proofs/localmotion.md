# Rotation of the twenty-one measured columns

OpenAI Codex, 2027-01-01. Use [the joint Gram prescription §§1–4](../../research/overlap_adjoint_20261205/overlap_joint_covariance_local_dec27.md)
with [moments](moments.md), [tiles](tiles.md) and
[sewing](sewing.md). There is an exact dependence
among the **linear** Gaussian inputs here. We prove
positive rank of the **measured** matrix in its presence.

## 1. The dependence and two rank tests

Write $Z$ for the seven oriented spatial Gaussian
columns of moments §1, $Q$ for their positive complete
orthogonal frame, $Y$ for the six clovers in increasing
plane order, and $P=Y(Y^tY)^{-1/2}$ at full column
rank. In particular
\[
            Y_{12}=(Z_1-Z_2-Z_3+Z_4)/4 .                           \tag{1}
\]
The joint law on this linear subspace has everywhere
positive density. In fact on each of the six planes
take all four signed faces. At the linear level
each has an edge parallel to the first direction of
that plane displaced to the signed second axis, with
the corresponding first sign, used by no other face.
For a different plane the displacement or direction
differs. Therefore the 24 curl rows on bonds are
independent. A nonzero combination has nonzero
trigonometric polynomial symbol, so its variance
after division by the square root of the Laplacian
is positive. This applies to the eight independent
colour copies. Passing to $Z$ and the other five
$Y$ is surjective, using the unused fourth quadrant
on 13. This proves the assertion.

The Gram matrix $G$ on $(Y,P,Q,Z_1)$ is strictly
positive. Suppose $Yv+Pw+Qb+t Z_1$ has zero mean
square for real coefficients. It vanishes on the
whole open maximal-rank subset of (1) by continuity
and positive density. Scale the inputs simultaneously
by a positive number. The degree-one part vanishes
separately. Varying the last five clovers freely
then using (1) gives $v=0,t=0$. Now fix $Z$ of
rank seven. Holding $Y_{12}=l e$ with $l>0$ and
$|e|=1$, vary the other five columns over orthogonal
systems in $e^\perp$. Flipping any one shows its
component in $w$ vanishes. The first polar column
is also variable. For example choose the second
clover $f+\lambda e$ with $f$ unit orthogonal to
$e$, the others orthonormal and perpendicular to
both. In the first two coordinates the polar factor
is
\[
   \frac1{\sqrt{(l+1)^2+\lambda^2}}
          \begin{pmatrix}l+1&\lambda\\-\lambda&l+1\end{pmatrix}.
\]
Hence $w_1=0$ and the frame gives $b=0$. This
proves rank 21. In particular the full eight colour
frame survives.

## 2. The mixing

For each colour $\operatorname{Cov}(Z_1,Y_{12})=\kappa$
of tiles (9). Indeed the multiplier of $Z_1$ relative
to a positive forward face is $e^{-i(k_1+k_2)}$.
Against the clover multiplier, the part even in
each axis is $\cos^2(k_1/2)\cos^2(k_2/2)$. The
remaining factor $(u_1+u_2)/\sum u_j$, $u_j=4\sin^2(k_j/2)$,
is even in every axis. For any other clover use
reflection of its axis outside 12 to get zero.
Thus $Z_1-Y_{12}$ is independent of the entire
Gaussian $Y$ by zero covariance, and orthogonal
in this Gram form also to $P$. In particular the
joint entry $8\kappa$ cannot be kept by fixing
$Z_1$ while turning plane 12 into 13. The oriented
last column of $Q$ is orthogonal to $Y,P$ by the
colour reflection law in moments §1.

Write $G=\left(\begin{smallmatrix}A&B\\B^t&D\end{smallmatrix}\right)$
with the two plane families first. Thus $A$ is
tiles (10) tensored with $I_6$, $D$ is moments §1
and $B$ uses the same Gaussian inputs subject to
(1). At a proper rotation let $R$ be the two copies
of the two-form action. On test coefficients use
\[
       (v,w)\longmapsto \big(Rv+(R-I)A^{-1}Bw,w\big) .              \tag{2}
\]
Here the dimensions are 12 and 9. In coordinates
$v+A^{-1}Bw,w$ the metric is
$A\oplus(D-B^tA^{-1}B)$ and this is $R\oplus I$.
This proves composition, continuity and invariance
of the whole polarized bilinear form, also on
complex coefficients. The convention fixes the
nine species modulo the plane span. For this
choice the mixed pairing forces the first component
in (2). In particular the measured $Z_1$ transforms
as $Z_1-Y_{12}+R Y_{12}$ in column notation. It
commutes with the internal conjugation sign on
the oriented normal. For included signed images
one can use their transported spatial frames in
the same argument. On a union of such columns
use the original Gram projection onto the common
twelve planes and fix the residual species, working
modulo any zero Gram combinations. This rule is
compatible with sublists on the common plane space.

Both ordinary and corrected equation rows carry
the same spin action, the transpose-contracting
tests its inverse transpose. The form $C^{-1}$ is
invariant by the spin relations of low §2. Each
local mixed estimate of sewing therefore retains
the product of $C^{-1}$, $G$ and the common-position
integral. Local ordinary surplus, local noise and
mixed entries with transported rows vanish by the
joint law. Apply the ordered exponential with the
same signs to see invariance on all finite lists,
including repeated profiles. The simultaneous action
on these labels is realized by linear combinations
of the original measured rows. It requires no
change to the unmarked coupling or the frame used
in the fine fluctuation comparison.
