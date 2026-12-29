# A nonzero quadratic mark from one shared connector

Use the hypotheses and sign order of [Amputation](amputation.md),
at zero tilt. In the original current units of
[Action (1)](../../overlap_e12_physical_draw_actions_20261229/action.md)
write $c=2d_\infty\kappa>0$, where $d_\infty$ is the successive limit
of $g\sqrt{a_N} Z_N/(h_Nt_N)$ with bare coupling $g$, and $\kappa$
is the one-component clover variance. Use [Tree (1), §3](../overlap_tree_compensation_dec29.md)
and [Shrinking (1)](../overlap_shrinking_compensation_dec29.md).

## 1. The two probes

Use widths $u,3u$ on the lift, $u=3^j/32$ fixed in physical units.
In the cell of side $3u$ with lower corner at the origin take the
child of side $u$ with corner displaced by $u$ along axis 2.
Keep **all** noisy coordinates of both grids in the transform.
Take a six-run clover $H_i$ on this child and a six-run noiseless
ordinary row $Y_j$ on its parent. Here $i,j$ are ordered labels.
Use the single-cell weights one and constant profiles one in Tree (1).
Take both colors in the first direction of the original orthonormal
adjoint frame. Use the positive spin test $f=\epsilon^T C$ constant
on the intersection. Choose its commuting spinor $\epsilon$ and
the spin row $b$ of $Y_j$ so that
$$
 f B_{\rho\sigma} C^{-1} b^T=1,\qquad
 B_{\rho\sigma}=\gamma_\rho\gamma_\sigma P_+,\qquad \rho<\sigma .
$$
The indices $\rho,\sigma$ specify a fixed clover plane, $P_+$ is
the chiral projector. Such a test exists since the matrix has rank
two. This choice of probe leaves the current normalization fixed.

Write $U$ for the fundamental transporter from the parent corner
to the child corner and $R=\operatorname{Ad}U$ for its matrix.
The six-run connector uses the single axis-2 interval. The tree
connector from the shared noise uses the **same** interval, since
the one nonzero ternary displacement is in that direction.
A reversal has the same diagonal entry. Use the real element
$R^1{}_1$ of this matrix in the stated frame. The active
field-order pairing of $H_i,Y_j$ before Haar averaging is
$$
       \frac{(u/a_N)^4}{(u/a_N)^2(3u/a_N)^2}R^1{}_1
                        =\frac19 R^1{}_1.                            \tag{1}
$$
The same intersection is used in the limiting prescription.
In particular both single marked means vanish when no other
slots are present. Indeed the adjoint action sends a fixed unit
vector to uniform area on the sphere, whence
$$
 \int R^1{}_1\,dU=0,\qquad
 \int (R^1{}_1)^2\,dU=\frac12\int_{-1}^1 x^2\,dx=\frac13
$$
for normalized Haar $dU$ and the first coordinate $x$.

## 2. The source coefficient

Let $\eta_i,\eta_j$ now denote the two noisy source columns at
these cells of color one. Use separate spectator labels for
$H_i,Y_j$. The limiting ordered cross entry in the noisy
source form is
$$
             \frac{3^{-5/2}}2 R^1{}_1\,\eta_i^T C^{-1}\eta_j.       \tag{2}
$$
Indeed the parent receives $3^{-1/2}Q_3$ applied to the child
noisy field, with a further independent noise of coefficient
$1/3$. Each of the $3^4$ child blocks of the coisometry $Q_3$
is $3^{-2}$ times the actual rotation. The child covariance
has coefficient $1/2$ in source order by
[Inverse (2)–(3)](../overlap_coincident_marks_inverse_dec26.md).
The two orientations of the cross term cancel the factor $1/2$
in the quadratic exponential, leaving (2).

Extract the ordered $H_i,Y_j$ spectator coefficient of the
mark on $H_i$ for $G$, or on $Y_j$ for $L$. It is understood
that the mark was already extracted first. At either of the
proper sublists the limiting marked numerator is zero even
with arbitrary noisy sources. A tree is never an active partner.
Consequently there is no term from a smaller marked list in
division or source inversion. With the full two positions the
degree-zero term is zero by (1), and all odd noisy degrees
vanish by parity. Thus degree two in $Z_\alpha/Z$ uses only
the two-source term and the body one. In field order the
active values are $+cR^1{}_1/9,-cR^1{}_1/9$ respectively,
and a passive odd pair is minus its source entry. With the
three odd fields in order $Y_j,\chi_i,\chi_j$, the varied
conversion has sign $(-1)^6=1$. Hence the two source coefficients
at these cells are
$$
 \begin{aligned}
 G&:\quad -\frac{c\,3^{-5/2}}{54}\,\eta_i^T C^{-1}\eta_j,\\
 L&:\quad +\frac{c\,3^{-5/2}}{54}\,\eta_i^T C^{-1}\eta_j .
 \end{aligned}                                                       \tag{3}
$$
All other pairs with a nonzero covariance with (1) must
carry the same two endpoints. For a different endpoint
integrate an independent gauge rotation there, using zero
adjoint mean. Diagonal pairs are constant in the connector
and also give zero. The same argument gives the color
selection by the normalized adjoint second moment. In
particular an unmarked noisy covariance joining the parent
to its zero-displacement child is constant and contributes
nothing to (3).

## 3. The classical coefficient

That zero-displacement child **does** enter the inverse.
At zero spectators, the direct Jacobian on the parent and
the child at its own corner, per color, is
$$
       \frac12\begin{pmatrix}1&3^{-5/2}\\3^{-5/2}&1\end{pmatrix}
                          \otimes C^{-1}.
$$
Indeed the diagonal parent coefficient is
$1/3+(1/3)(1/2)=1/2$. Every other intercell entry with
distinct corners has zero Haar mean, and disjoint children
have no common births. The shifted child therefore has
Jacobian $C^{-1}/2$. Set all other **classical** entries to
zero, including the zero-displacement child. To first degree,
$$
       \eta_i=2C\varphi_i,\qquad
       \eta_j=\frac{2}{1-3^{-5}}C\varphi_j .
$$
Only these linear terms enter the requested degree, by the
proper-sublist and zero-degree cancellations above.
Since $C^T C^{-1}C=-C$, the respective spectator coefficients
of [Amputation (1)](amputation.md), quadratic in these classical
slots, in either $\Gamma$ or $\mathcal K$, are
$$
 \boxed{\begin{aligned}
   G\text{ on }H_i&:\quad
        \frac{2c\,3^{-5/2}}{27(1-3^{-5})}\,\varphi_i^T C\varphi_j
        =\frac{c}{121\sqrt3}\,\varphi_i^T C\varphi_j,\\
   L\text{ on }Y_j&:\quad
       -\frac{c}{121\sqrt3}\,\varphi_i^T C\varphi_j .
 \end{aligned}}                                                      \tag{4}
$$
The scalar subtraction is independent of $\varphi$.
On the two marks together the original first variation
cancels. Taking independent Haar means in (1) and (2)
would instead give two spurious zeros. Dropping the
zero-displacement child before inversion would replace
$121$ by $243/2$. In the final physical current units the
two entries carry the same phase and the same inverse square
root of the translation coefficient as in Action §2.
