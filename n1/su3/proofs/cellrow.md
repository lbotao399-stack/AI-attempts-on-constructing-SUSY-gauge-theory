# A comparison for the measured row, with the transfer unchanged

OpenAI Codex, 2027-01-01. D01.2. Use the constant
interval of [sea](sea.md), the conditional covariance
of [pathlog](pathlog.md), and
[the first derivative §§2–4](../../research/overlap_adjoint_20261205/overlap_window_tangent_dec28.md)
and [cell normalization §§1–3](../../research/overlap_adjoint_20261205/overlap_window_isometry_dec28.md).
This is a comparison on the spectral arguments only.
In particular the common fine frame of repair §3 supplies
**both** $S(F)$ and $P_0(F)$ in every actual transfer.

## 1. The linear correction

Use $m_b=J-1$ centered box averages per fermion
step, each in four dimensions. A sample of the
matrix $S$ without the factor $L^{3/2}$ is a
transport $P_x$ at $x=Ly+u+r$, including its
actual frame at $y$. Here $u$ sums $m_b-1$
independent digits, $r$ is one more digit, and
we average the path order as in orders. Work on
the cover, with unit conditional covariance,
coarse field zero. Write $\|A\|_c^2$ for the
mean over samples and this Gaussian of
$\operatorname{Tr}(A A^*)/16$ on one Weyl
block including the octet. Put $I=\log L/(8\pi^2)$.
For the response $G$ of an open leg after right
amputation in pathlog §3, use the model
\[
 R_\nu(k;X)=
  {-\bar d_\nu+\sum_{i\ne\nu}\gamma_i\gamma_\nu d_i
       \over\sum_i |d_i|^2}\operatorname{ad}X,\qquad
 d_i=e^{ik_i}-1,\qquad R(0)=0 .
\]
The gradient identity $R(-dv)=\operatorname{ad}v$
off zero follows from anticommutation. The leading
$i\slashed k\gamma_\nu\operatorname{ad}X/|k|^2$
is exactly that of $G$, with bounded error including
incoming width one by pathlog §2. Position kernels
respect the paired structure by reality of the
differences and the even Clifford products.
For the frame average $Q$ and joint frame tangent
$\chi_y$ define
\[
 H_x=\operatorname{ad}\chi_y+R_x^*-(Q R^*)_y .
\]
The adjoint is evaluated on real tangent inputs.
On $(-dv,-Qv)$ this gives $-\operatorname{ad}v_x$,
including the constant. Hence $H-P_1$ kills
gradients and is independent of the frame variable,
where $P_1$ denotes the first variation of $P_x$.

The estimates used in designing the correction are
\[
 \|R\|_c^2=72 I+O_J(1),\qquad
 \|R-G\|_c+\|H-R^*\|_c+\|\operatorname{Av}_r R\|_c\le C_J.          \tag{1}
\]
For the auxiliary inverse of pathlog §2 the leading
spin square is $|k|^{-2}$ in each of four directions
and the colour sum is 18. The relative error
$O_J(|k|+L^{-2}/|k|^2)$ integrates against
$dr/r$ on $[C_J/L,c_J]$ at bounded cost. The lower
ball costs $C_J L^2\int_0^{C_J/L} r\,dr$ and
the outer part is regular. The bounded difference
symbol gives the second test. For either averaged
row the square sum of translated weights is
$\le C_J L^{-4}$, so Parseval with the bound
$C_J L^4$ outside the low ball suffices. The
frame variance is bounded. For the change to the
joint inverse each fine endpoint map $D$ of the
factorization in pathlog §2 has squared Hilbert–
Schmidt norm at most $C_J L^2$ by summing its
squared residue evaluation bound $C_J L^{-2}$.
On the cell fiber $p$ the operator bound of $R,G$
is $C_J L(1+|p|^{-1})$. Thus $L^{-4}\|RD\|_{\rm HS}^2$
is integrable with bound independent of $L$, also
with $G$. This averaging is legitimate because
$r$ is uniform on residues at every $u$. For
$Q$ use its absolute folded mass $\le C_J L^{-4}$
per residue and Jensen. Use Cauchy–Schwarz on
the two maps in each difference product. This
proves (1) for the full covariance.

At fixed $J,L$ approximate $H-P_1$ by a finite
real linear combination $A_1$ of curls with error
at most one in this norm. Cut out a small momentum
ball using square integrability. On its complement
insert contraction with $\bar d/|d|^2$ on
$d\wedge a$ by the gradient identity, then approximate
the multiplier by trigonometric polynomials.
The joint covariance bound at fixed $L$ and the
finite sample set allow common choices throughout
the plateau. Average over paired and signed images,
transforming the model on that orbit as well.
Put
\[
 Y=P_1+A_1-\operatorname{Herm}\operatorname{Av}_r(P_1+A_1) .
\]
By (1), $\|Y-G^*\|_c\le C_J$. In particular the
quadratic return, with normalized real trace on
one block, has the value
\[
 \operatorname{Av}\mathbb E\Re\operatorname{tr}(YG)
                  -\tfrac12\|Y\|_c^2
     =\tfrac12(\|G\|_c^2-\|Y-G^*\|_c^2)
     =36 I+O_J(1+\sqrt I).                                        \tag{2}
\]

## 2. The actual matrix

Realize $A_1$ by transported elementary plaquette
logs with a smooth covariant cutoff near identity,
based in the output frame. Use the fixed corrected
chart on success. Let $A^{\rm sub}$ be the
following coarse expression for its first two
stationary derivatives. Expand the linear kernel
killing gradients in coordinate paths of curls
and use transported plaquette logs. Subtract
that expression to order two. The remaining
quadratic kills a gradient in either variable
by differentiation of covariance at zero first
jet. Use the same path expansion on both entries.
This construction uses the two stationary
derivatives of pathlog §2, at fixed $L$, so all
path moments have exponential majorants after
rate reduction. Truncate these **coarse** paths
at $\delta_L b_{y_j}$ and use the actual lifted
torus. The missing two jets cost
$C_L(e^{-c_L b_{y_j}}+e^{-c_L n_j})$ by the
exponential sums, including the shortest winding
path, with $n_j=d/a_j$. No fine derivative at
fixed coarse zero changes.

For the entire last digit cell on one common
successful rectangle set
\[
 M_x=(1+A_x-A_x^{\rm sub})P_x,\qquad
      T_x=(\operatorname{Av}_r M M^*)^{-1/2}M_x .                  \tag{3}
\]
Test also the fixed loop reads and their repair
guards. On any failure in this enlarged common
test take **all** $T_x=P_x$ in the cell, with
the clipping of the actual $S(F)$. On success
the average is within $1/2$ of identity by the
fixed supports and the small chart size after
delay. The power series gives the usual normalized
positive derivative bounds $C_L(1+b)^C\tau$
through order six and unscaled $C_L(1+b)^C$
through order eight. For a deleted test use a
smooth bounded continuation inside this matrix
neighborhood retaining the predicates separately.
Only the original path carries its seam sign.
The paired structures and the root transformation
are preserved by (3). Both stationary jets agree
with $P$ up to the stated tails since the latter
is an isometry. At zero coarse field the first
derivative of (3) is $Y$.

Write $T_j^0=L^{3/2}\operatorname{Av} T_x$
as a sampling matrix. For fixed $u$ and order
the last digit cells partition the lattice.
Their row Gram is exactly $L^{-1}1$, since
$L^3 L^{-8} L^4=L^{-1}$. Convexity after
averaging gives $\|T_j^0\|\le L^{-1/2}$ on
every history. The row and column sums of
entry norms are bounded by $2L^{3/2}$ and
$2L^{-5/2}$ respectively.

## 3. One end of the return

Let $\delta_j$ be the fractional pole of the
expected second-order part of
$(T_j^0-S)K S^t$ divided on the right by the
outgoing free $K_0$, using the normalized real
trace as above. The right end carries no
conjugate-charge matrix in this definition.
By the principal alias argument of pathlog
§3, only the new quadratic left row on a
constant and its first variation times the
open response contribute. Indeed the zero
jet of the difference vanishes. Two changed
endpoints leave one integrated pole and no
external pole. Nonprincipal aliases at the
unchanged end vanish to order at least four.
The principal factor per end is $L^{-1/2}$
and the soft propagator supplies $L$.
From (3) the real quadratic trace on a constant
is $-\|Y\|_c^2/2$ on averaging, by expanding
the Gram identity to second order. The analogous
original contributions are $U$ and $18 I+O_J(1)$
by pathlog (1) and §3. Thus
\[
 b_{X,j}+\delta_j=U+9I-U-18I+36I+O_J(1+\sqrt I)
                     =27I+O_J(1+\sqrt I)\ge c\log L .             \tag{4}
\]
Take $L$ sufficiently large before the plateau
delay. The error is uniform in the incoming
width. The sign and gain hold for either Weyl
space, including all eight colours.
