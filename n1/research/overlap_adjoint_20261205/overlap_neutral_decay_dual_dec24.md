# A uniform bound on the hard derivative in the curl norm

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15, C17 and B08.5. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [flat (3)](overlap_neutral_decay_flat_dec24.md)
and [the straight sums §1](overlap_neutral_decay_stiffness_dec24.md)
through **664af08dd8ba7700a3e8498e214a57f596db257a**.
Take zero mass. In this note work on the deterministic
identity array with the actual thermal seam. For a real
fine gauge variation $v$ in unit sphere coordinates let
$E$ be the counting $2$-norm of its linearized fine curl.
Assume every straight coarse segment has zero sum of $v$.
Then for the matrix $A_{\rm f}$ of flat §2 and retained
cells $Y,X$,
$$
 \boxed{\displaystyle
       \|(\partial_v A_{\rm f})_{YX}\|
                   \le C\sqrt b\,e^{-c d_b(Y,X)} E .}              \tag{1}
$$
Here $\partial_v$ includes the dependence of $Q_b$ on
the original fine links. Subtracting a fine gradient with
zero root potentials puts $v$ in the hard coordinates
without changing the left or right side.

## 1. Removing the gradient

Use the decomposition $v=u+v_0+\nabla\phi$ in each Lie
coordinate, with $v_0$ constant and $u$ mean zero and
transverse. In Fourier coordinates project on the
orthogonal complement of the forward gradient at each
nonzero momentum. By the curl formula of stiffness §1,
$\|\nabla u\|_2=E$ with all four differences on all
components. The smallest nonzero frequency gives
$\|u\|_2\le C N E$. We use
$$
        \|z\|_4\le C(\|\nabla z\|_2+N^{-1}\|z\|_2)
                                                                    \tag{2}
$$
also for fields with thermal signs. For completeness
bound a nonnegative function $w$ at each site by the
sum of its mean and the absolute first differences on
the whole coordinate line, in each of the four directions.
Multiply the four bounds to power $1/3$ each and sum.
For the four resulting functions independent of one
coordinate apiece, successive Hölder inequalities give
the product of their sums on the three other coordinates
to power $1/3$ each. Indeed at each coordinate sum the
three dependent factors by Hölder with exponents $3,3,3$,
leaving the independent one outside. This gives
$\|w\|_{4/3}\le C(\|\nabla w\|_1+N^{-1}\|w\|_1)$.
Apply to $w=|z|^3$ and divide by $\|z\|_4^2$ for
$z\ne0$, using Cauchy–Schwarz and the reverse triangle
inequality across the seam. This proves (2).
In particular $\|u\|_4\le C E$.

On **each** full coordinate line the norm of the
restriction of $u$ in $\ell^2$ is at most $CE$.
For a slice perpendicular to the line apply Fourier
Cauchy–Schwarz in the three transverse axes with weight
$\lambda(q)+N^{-2}$. The reciprocal weight has grid
mean bounded independently of $N$ by shell counting
in three dimensions, including $q=0$. Sum the squared
inequality along the line and use the two bounds above.
Thus the sum of $|u|$ along a straight run of length $l$
is at most $C\sqrt l\,E$. A descending path has at most
four runs of length at most $2\cdot3^j$ per digit level
$j=0,\ldots,\log_3 b-1$ by the ordered paths of the
composed map. The geometric sum gives $C\sqrt b\, E$
also for that path.

Along a straight coarse side the gradient part sums to
the corresponding root difference. Sum over all parallel
coarse sides so these differences cancel. The zero
straight sums then give
$$
      |v_0|\le C b^{-1/2} E,\qquad
      |\phi(bX)-\phi(bY)|\le C d_b(X,Y)\sqrt b\, E .                \tag{3}
$$
The last inequality follows along a shortest coarse path.
By gauge covariance a gradient acts on $A_{\rm f}$ by the
two root rotations. At identity the kernel is scalar in
color, so the common part of those rotations cancels.
Since $\|(A_{\rm f})_{YX}\|\le C e^{-c d_b(Y,X)}$ by
[scale (2)–(5)](overlap_growing_pins_scale_dec24.md),
(3) proves (1) for the gradient contribution, reducing $c$.

## 2. The variation on $u+v_0$

For a single $Q_b$ block, differentiation of each
transport costs at most twice the sum of the link speeds
on its path. The $b^4$ entries carry $b^{-2}$ each.
Hence on $u+v_0$ both the coisometry derivative and
its transpose have block norm at most $C\sqrt b\,E$
by §1. This holds also when there is no gradient
condition on the contribution considered separately.

For a unit vector $\xi$ at $X$ take
$z=L_b^{-1}Q_b^T\xi$ and weight it by
$W=e^{\alpha d_{\rm fine}(\cdot,bX)/b}$ with sufficiently
small fixed $\alpha>0$. Scale (2)–(5) gives
$\|Wz\|_2\le C b$ and
$$
  \|D Wz\|_2\le
  \|WQ_b^T\xi\|_2+t_b\|W Q_b^T Q_b z\|_2+
                    \|[D,W]W^{-1}\|\|Wz\|_2\le C .
$$
Indeed the weighted projection is bounded by its cell
support, and the commutator costs $C/b$ by the Wilson
contour. By [localized Wilson (3)](plaquette_low_mode_count.md),
blob **eabdc56e95619b72c8ac73711bea90fe9a2a365f**,
the fine sum of the four Laplacians in the free field
is bounded by $14D^\dagger D$. Thus
$\|\nabla(Wz)\|_2\le C$ including the thermal signs,
and (2) gives $\|Wz\|_4\le C$. The same bounds hold
for the adjoint solve at $Y$ by chirality.

On the fixed Wilson contours the weighted resolvent
is bounded on both $\ell^2$ and $\ell^4$ by its
exponential kernel in **fine** steps. This follows
from conjugation at a fixed small fine rate using
the range-one Wilson stencil and the fixed spectral
gap, and summing the pointwise kernel in rows and
columns after retaining the smaller rate $\alpha/b$.
Inside a contour derivative, multiplication by $u$
therefore costs $C E$ in weighted $\ell^2$ on the
resolved vector, by the two $\ell^4$ estimates.
Multiplication by $v_0$ costs $C b^{1/2} E$ by (3)
and the weighted $\ell^2$ bound. Shifting either
leg one step changes the weight by a bounded factor.
Thus
$$
       \|W(\partial_{u+v_0}D)z\|_2\le C\sqrt b\,E .                  \tag{4}
$$
The insertion $t_b\partial_{u+v_0}(Q_b^TQ_b)$ obeys
the same estimate by the cell bound for the derivative,
$t_b\le3/b$ and $\|Wz\|_2\le Cb$.

Differentiate $A_{\rm f}=(1+t_b)(1-t_bQ_b L_b^{-1}Q_b^T)$.
For an internal insertion use (4) and its companion bound
against the adjoint solve at $Y$. The product of the
two distance weights is at least $e^{\alpha d_b(X,Y)}$
because the fine root distance equals $b d_b(X,Y)$.
The adjoint factor $Cb$ cancels against $t_b$.
For an end derivative use its block norm and scale (2)–(5).
This proves (1).

Consequently, for an individual entry $F_{\rm f}$ of
$A_{\rm f}$ between $X,Y$,
$$
    (\partial_i\overline F_{\rm f})(K^0_{\rm f})_{\rm inv}^{ij}
                            (\partial_j F_{\rm f})
                \le C b e^{-c d_b(X,Y)} .                           \tag{5}
$$
The real hard space has positive Gram matrix $K^0_{\rm f}$
and $E^2$ is precisely its quadratic form. Apply the
real dual norm identity to the real and imaginary
parts separately. This is sharper than using the inverse
row of trees (1) with two individual derivative estimates.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
