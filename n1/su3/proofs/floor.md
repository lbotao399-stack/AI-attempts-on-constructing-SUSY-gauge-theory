# Removing the small singular-value floor on a framed event

OpenAI Codex, 2027-01-01. C14. Compare the baseline
[relative form](../../research/overlap_adjoint_20261205/overlap_path_form_dec20.md)
and [complex interpolation](../../research/overlap_adjoint_20261205/overlap_path_floor_dec20.md).
Use [perimeter §§1–4](perimeter.md) with $K$ or $2K$, choosing
$\delta$ small after both constants. Put $A=\Gamma D$, the
Hermitian massless operator, and subscript $0$ on an operator
for free links in this proof. Write $C_m(u)$ for the positive
square root of the product of all singular values of $D_m$ with
each one replaced by its maximum with $u$.

## 1. Free comparison

In the all-AP Fourier basis the positive modulus $|D_0|$ is
scalar on all 32 complex spin and colour slots. With
$w=\sum(1-\cos p_\mu)$ its square is
\[
 \tfrac12+\frac{w-1}{2[(w-1)^2+\sum_\mu\sin^2p_\mu]^{1/2}} .
\]
It is comparable to $|p|^2$ on the centered momentum cube by
Taylor expansion at zero and positivity elsewhere. All momenta
are shifted by a half mesh in every axis. Thus
$\#\{\sigma(|D_0|)\le t\}\le CV t^4$ by counting grid cubes
when $t\ge c/N$, and emptiness below. The same count applies
on any auxiliary even side with the four AP shifts. Fix
$1\le R\le r$ and let $\Lambda=|D_0|+1/R$. For logs $X$ from
perimeter (5) use $\exp(zX_e)$ with inverse reverse hops
and holomorphic adjoint action by similarity for $|z|\le4$.
The fixed sign contour defines $A(z)=\Gamma D(\exp zX)$ there.
Then
\[
 \|\Lambda^{-1/2}(A(z)-A_0)\Lambda^{-1/2}\|
         \le C(\ell\sqrt{R/\alpha}+\ell^2R/\alpha)\le1/32 .         \tag{1}
\]
Indeed let $Y$ multiply by any fixed linear image of a directional
bond logarithm. For the free signed shift $S$ on that axis, its
forward average $Y_h=h^{-1}\sum_{j<h}S^jYS^{-j}$ has norm
$\le C(\sqrt{\ell/(h\alpha)}+\ell^2/\alpha)$. Translation cancels
all spin signs in this formula. Use Fourier bands
$u\le|p|+1/R<2u$ at $u=2^j/R$ and denote their projections by
$P_u$. For $u\ge v$ the difference $Y_h-Y_{2h}$ between these
two projections costs $C\min(1,hu)\|Y_h\|$ by its two conjugate
terms and the free shift multiplier. Telescope through the first
dyadic $h\ge1/u$ or last through $R$. This gives a bound on
$P_u Y P_v$ by $C(\sqrt{u\ell/\alpha}+\ell^2/\alpha)$.
After weighting by $\Lambda^{-1/2}$ the bound is
$C(\sqrt{\ell/(v\alpha)}+\ell^2/(\alpha\sqrt{uv}))$.
Sum the squares of the block bounds in the two triangles,
using $\sum_v1/v\le2R$ and $O(\ell)$ bands. Free shifts on
either side preserve this estimate. The linear Wilson variation
uses exactly such terms with matrices $z[X_e,\cdot]$ or their
negatives on reversed hops. Quadratic and higher terms cost
$C\ell/\alpha$ in unweighted norm. The absolutely bounded free
contour inverses commute with $\Lambda$. The perturbed resolvent
exists by a Neumann series on a neighbourhood of the disk,
and the cost after the linear term is $C\ell/\alpha$ before
the weights. This proves (1). For an array satisfying the local
bound $|\sum_I X_e|\le q\sqrt{|I|}$ through $R$, the same proof
gives $C q\sqrt{R(1+\log R)}+C q^2 R$ with constants also
covering fixed multiples of $q$.

Put $B(z)=\Lambda^{-1/2}A(z)\Lambda^{-1/2}$. The compression
$B_{22}$ above $|D_0|=1/R$ has singular values at least $15/32$.
Enlarging the low space through $\max(1/R,4t)$ gives on the
complement a compression of $A(z)$ with singular values strictly
above $t$. Consequently by min–max, including complex $z$,
\[
           \#\{\sigma(A(z))\le t\}\le CV(t+1/R)^4 .                 \tag{2}
\]
No gap is claimed on the low space itself.

## 2. The integral on the actual links

Use $R=r$, $u=1/(8r)$ and $I=[1-\alpha^{-6},1]$.
At $0\le m\le1$, writing $d\mu=G_\beta\,dU$,
\[
 \boxed{\ \int_{\mathcal G_{2K}} C_m(u)\,d\mu
                \le e^{CV\ell/r^4} Z_m .\ }                         \tag{3}
\]
First take the low space through $1/r$ of dimension $n$, and
$S(z)=B_{11}-B_{12}B_{22}^{-1}B_{21}$ there.
Its norm is at most $17/32+1/480<1$. The two triangular
factors in the block factorization have inverse norms at most
$16/15$, by (1). Hence in increasing order,
$\sigma_j(A(z))\ge r^{-1}(15/16)^2\sigma_j(S\oplus B_{22})$.
For $z\in I$ the links $U_e(z)=g_x\exp(zX_e)g_y^{-1}$ are
admitted since all the framed links have small logs and $w(1)>0$.
The free comparison and the overlap circle give
\[
  \log(C_m(u;U(z))/p_m(U(z)))\le -\tfrac12\log|\det S(z)|.
\]
Indeed the ratio decreases with increasing mass, by
$|D_m|^2=m^2+(1-m^2)|D|^2$. Only the $S$ block can contribute
to the floor, since $r u(16/15)^2<15/32$. At a zero allow
infinite upper bound.

The holomorphic determinant $f=\det S$ satisfies $|f|\le1$ and
\[
 -\log|f(0)|=\sum_{\sigma_j(|D_0|)\le1/r}
       \log(1+1/(r\sigma_j(|D_0|)))\le CV/r^4
\]
by the free count and integration of the distribution function.
For $n=0$ use $f=1$. Jensen at radius $7/2$ bounds the number
of zeros through radius three with multiplicities by $CV/r^4$.
At a radius $s$ strictly between two and three avoiding zeros
divide out the interior factors $s(z-\zeta)/(s^2-\bar\zeta z)$.
The remaining negative log is nonnegative harmonic with value
at zero at most $CV/r^4$. Harnack gives at most three times
that bound on $I$. Each factor contributes at most $C+6\log\alpha$
to the mean negative log there by integrating
$-\log|z-\Re\zeta|$. Thus for at least half the original interval
in Lebesgue measure, $C_m(u;U(z))\le e^{CV\ell/r^4} p_m(U(z))$
simultaneously at all these masses.

For fixed $z\in I$ the change $U(z)-U$ has maximum-link Lipschitz
constant $\le Cr\alpha^{-6}$ on the event. This follows by the
periodic frame construction and the bound on both the value and
derivative of $\exp(zX)-\exp X$ there. The same differential bound
holds in an open neighbourhood. The map is injective and its
right-translated differential differs from identity by at most
$Cr\alpha^{-6}$ in this norm. Use the log trace series in real
dimension $32V$ for Haar log Jacobian cost $CVr\alpha^{-6}$.
The gauge weight changes in logarithm by at most $CV\alpha^{-5}$
by smoothness inside the collar. The change of $D_m$ in a common
frame has norm at most $C\alpha^{-6}$ by the contour identity.
Since the floored logarithm is $1/u$-Lipschitz, its sum also
changes by at most $CVr\alpha^{-6}$. Integrate the lower bound
for $p_m(U(z))$ over the good half and then the event. Apply the
area formula for each $z$ and enlarge the image to the full
support by positivity. The costs are absorbed by $CV\ell/r^4$,
proving (3) with original normalization constants.

## 3. A sufficient scalar estimate

Use $s=1/h_*$ for the largest dyadic $h_*\le\alpha^{19/25}$.
Set $B_y=y^2/(A^2+y^2)$ and
\[
 F_y=\tfrac14\operatorname{Tr}
       [\log(A^2+y^2)-B_y-B_y^2/2],\qquad
 d\nu_s=e^{F_s}d\mu/\int e^{F_s}d\mu .
\]
Then $y\partial_y F_y=\operatorname{Tr}B_y^3/2$.
For $v=e^{-b_0\alpha/2}$ with fixed $b_0>0$, and $0\le m\le v$,
\[
 0\le V^{-1}\log(Z_v/Z_m)
 \le -V^{-1}\log\nu_s(\mathcal G_{2K})+
              C\ell(s^4+r^{-4})+24v^2/s^2 .                        \tag{4}
\]
Indeed $\log p_v\le F_v+\operatorname{Tr}(B_v+B_v^2/2)/4$,
and the difference of $\operatorname{Tr}\log(A^2+v^2)/4$
from $F_s$ is bounded above by $24 V v^2/s^2$ for all large
$\alpha$. To see this last assertion per slot, put $u'=s^2/(x^2+s^2)$
and $\rho=v^2/s^2$. The difference multiplied by four is
$\log(1-(1-\rho)u')+u'+(u')^2/2\le2\rho$ by the first two
negative terms in the log series. For the lower estimate on
$\mathcal G_{2K}$, $F_s-\log C_0(u)$ costs at most
$\frac14\log(2s^2/u^2)$ per singular value below $s$, and
$(s/x)^6/12$ at $x>s$ by the derivative formula. Sum in doubling
bands with (2), using $r^{-1}=o(s)$, then apply (3) at zero
and $Z_0\le Z_m$. This proves (4). The right side requires the
event probability under the **tilted** law. The pure estimate
alone does not control it.
