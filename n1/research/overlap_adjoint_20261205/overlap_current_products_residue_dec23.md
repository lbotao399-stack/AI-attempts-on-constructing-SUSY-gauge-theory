# Exact inverse-cube residue of the full clover current pair

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap E13 at C14 and D01.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use the [original law](overlap_current_products_target_dec23.md)
and [curvature projection (1)](overlap_current_products_low_dec23.md)
at **2426a006e521c64f0860b3162a1c821c41fe25d6**.

## 1. The matrix and its coefficient

Keep the current at its original dilation
$$
    S_\mu(f)=\frac{a^{1/2}}{g}\sum_{x\ {\rm sites}} f(ax) S_\mu(x),
    \qquad S_\mu(x)=M_\mu(x)\lambda(x).
$$
For color $i$ the block of $M_\mu$ is
$\sum_{p\ {\rm positive\ planes}}\gamma^p\gamma_\mu F_p^i$
with $\gamma^p=\gamma_\rho\gamma_\sigma$ at $p=\rho\sigma$.
Use smooth scalar tests $f,h$ supported in a fixed physical box.
At $m>0$ let $\langle\cdot\rangle_{m,U}$ denote the conditional
fermion integral at links $U$ divided by $p_m(U)$.
The estimate below is in $L^r(\mathbb P_m)$, $1\le r<\infty$,
for the actual **same-mass** link law.

Let $D_{\rm sc}(k)$ be the scalar part of the free $D$ in
[the breaking calculation §1](overlap_edge_pole_dec23.md)
and $u_\mu=4\sin^2(k_\mu/2)$,
$u=\sum_{\mu\ {\rm axes}}u_\mu$. For any fixed positive plane
$p=\rho\sigma$ put
$$
 \begin{aligned}
 I_m&=\int_{[-\pi,\pi]^4}
       \frac{m+(1-m)D_{\rm sc}(k)}{m^2+(1-m^2)D_{\rm sc}(k)}
       \frac{u_\rho+u_\sigma}{u}
       \cos^2(k_\rho/2)\cos^2(k_\sigma/2)\frac{d^4 k}{(2\pi)^4},\\
 \mathcal P_{\mu\nu}&=\delta_{\mu\nu}1-\gamma_\mu\gamma_\nu/4 .
 \end{aligned}                                                       \tag{1}
$$
Use zero at the isolated zero momentum. The second line gives
the orthogonal projection on the kernel of the gamma trace in
the orthonormal vector frame. The integral is independent of
the choice of plane. At $m=0$ the first fraction is one off
the origin. With $\ell=1+\log\beta$, uniformly for
$\beta^{-1/2}\ell^3\le m\le1$,
$$
 \boxed{\displaystyle
 \left\| a^3\langle S_\mu(\bar f) S_\nu(h)^T\rangle_{m,U} C
     -24 I_m\,\mathcal P_{\mu\nu}
                    \int_{\mathbb R^4}\overline{f(X)}h(X)\,d^4X
           \right\|_{L^r(\mathbb P_m)}
       \le o(1)\|f\|_{C^1}\|h\|_{C^1}.}                           \tag{2}
$$
$C$ multiplies the second spinor on the right. Equation (2)
includes the entire mass range of the target for sufficiently
large cutoff, and also smaller positive masses. It retains the
opposite-chirality propagating term before taking the limit.
Section 5 gives an exact massless **Hermitian-part** statement.
The inserted $a^3$ measures the divergence of the original product.

At fixed links the field covariance is $-D_m^{-1}C^{-1}$.
The charge transpose is
$C^{-1}(\gamma^p\gamma_\nu)^T C
   =\gamma_\nu\gamma^p=-(\gamma^p\gamma_\nu)^\dagger$.
Thus the matrix before subtraction in (2) is exactly
$$
 \frac{a^4}{g^2}\sum_{x,y\ {\rm sites}}
  \overline{f(ax)}h(ay)M_\mu(x)D_m^{-1}(x,y)M_\nu(y)^\dagger .     \tag{3}
$$
The two minus signs cancel. Contract with fixed external spinors.
This reduces (3) to forms $(v,D_m^{-1}w)$ for finite sums of the
columns in the curvature projection theorem. The scalar product
is antilinear in the first entry.

## 2. Removing a small spectral interval

On $|D|=s$, the magnitude of $D_m$ is
$\sqrt{m^2+(1-m^2)s^2}\ge\max(m,s)$ by normality and
$D^\dagger D=(D+D^\dagger)/2$.
Use a continuous scalar cutoff $\chi_\delta$ between zero and
one, zero on $[0,\delta]$ and one above $2\delta$, for fixed
$0<\delta<1/8$. Estimate the part of (3) with multiplier
$1-\chi_\delta(|D|)$ in $L^r$. Suppress the two test norms.

Use dyadic intervals $(t/2,t]$ starting at $2\delta$ and ending
at an upper endpoint in $[t_0,2t_0)$, where $t_0=(\ell/\beta)^{1/4}$.
The norm on each interval is at most
$$
 \frac{2}{t}
 \left\|\ \|\Pi_t v\|_2\ \right\|_{L^{2r}}
 \left\|\ \|\Pi_t w\|_2\ \right\|_{L^{2r}}
                  \le C_r t(1+|\log t|)^2 .
$$
All smaller singular values, including exact zeros, cost at most
$C_r t_0^2(1+|\log t_0|)^2/m$. Their total together with the
interval sum is at most
$$
             C_r\big[\delta(1+|\log\delta|)^2+\ell^{-1/2}\big] .    \tag{4}
$$
There is no interchange between a fixed-mass expectation and an
uncontrolled mass limit. It is the projected **source** estimate
that offsets the factor $1/m$ here.

## 3. The remaining continuous function of the overlap

For fixed $\delta$ approximate
$\chi_\delta(|z|)/(m+(1-m)z)$ on the circle $|2z-1|=1$ times
$[0,1]$ in $m$, assigning zero at $z=0$. The function is jointly
continuous, so polynomials in $z,\bar z,m$ approximate it
uniformly by Stone–Weierstrass. Normal functional calculus gives
the same operator error. By [marked locality §2](marked_locality.md)
a fixed such polynomial is approximable in operator norm by
a fixed finite-range polynomial in the thermal Wilson shifts.
The series for the polarity converges uniformly on the collar
and the free lattice. Both errors in (3) cost at most their
operator norms times $\|v\|_2\|w\|_2$, bounded in all fixed
moments by [the rectangle estimates (3)](overlap_current_products_low_dec23.md).
No number of offsets enters this initial approximation.

For a fixed polynomial there are finitely many fine offsets.
For one such offset $e$ in a kernel from $x+e$ to $x$, insert a
fixed return transport $T_e(x)$ to $x$. The block may be replaced
by its infinite free spin matrix at that displacement times
$T_e(x)$, in the integrated quadratic form, with error tending
to zero in every fixed $L^r$. To see this, make a tree gauge
in a fixed box containing the paths, the return transport and
both clovers. If all box face deficits are below a fixed small
$\tau$, each tree loop differs from one by at most
$C_{\rm box}\sqrt\tau$ by a finite plaquette filling. The same
error bound holds for the polynomial coefficient in this frame.
The weighted absolute clover product has bounded $L^r$ norm
by the square estimate (3) of that note and Cauchy–Schwarz.
On failure at a **specified** position the probability is at most
$C_{\tau,\rm box}e^{-c_\tau\beta}$ by
[the inverse margin estimate (1)](overlap_exponential_collar_dec23.md)
since $\log(1/m)\le\frac12\log\beta$. The two scaled clovers
cost at most $C\beta$ there. Sum using the $L^r$ triangle
inequality and $a^4$ weights, then let $\tau$ decrease to zero.
All comparisons are uniform over the positive interval of (2).
The seam may be placed away from the fixed physical support.

Replacing $h(a(x+e))$ by $h(ax)$ costs $O(a|e|)$ for unit test
norm by the same absolute moment bound. Apply
[clovers (1)–(3)](overlap_edge_clovers_dec23.md),
blob **4ad99cdf9a9acfa936ddf223a5d45a1918927f6f**.
Each color dot gives three times the specified Gaussian
covariance $K(p,q;e)$ times the test integral. Taking finite
Fourier sums on the free polynomial therefore gives the free
matrix symbol multiplied by three times the clover symbol.
In detail the displacement of the kernel is $-e$, the phase
of $K$ is $e^{\mathrm i k\cdot e}$ and $K$ is even in $e$.
Uniform approximation in the symbol costs a constant times its
supremum error since the clover symbol is bounded. Remove the two
polynomial errors, still at fixed $\delta$.

## 4. Spin and plane calculation

The free scalar of $D_m^{-1}$ is the first fraction of (1)
since $|D|^2=D_{\rm sc}$ in the free symbol. Its vector part
is odd in $k$ while the clover tensor is even. The cutoff is
also even. For distinct planes the scalar part integrates to
zero, by disjoint coordinate supports or reflection of a
direction in just one plane. At coincident planes the clover
symbol is exactly the second fraction times the filters in (1).
The integrable bound $D_{\rm sc}^{-1/2}$ suffices to remove
$\chi_\delta$ uniformly in $m$. Indeed $D_{\rm sc}$ is strictly
positive away from zero and $D_{\rm sc}(k)=|k|^2/4+O(|k|^4)$
near zero by the free expression. This bound also proves
continuity of $I_m$ down to $m=0$. Equation (4) removes the
corresponding part in the actual measure.

For a common plane $p$ the spin product is
$-\gamma^p\gamma_\mu\gamma_\nu\gamma^p$. Six planes give
$6\,1$ on the diagonal. For different axes, two commute with
$\gamma_\mu\gamma_\nu$ and four anticommute, giving
$-2\gamma_\mu\gamma_\nu$. The sum is $8\mathcal P_{\mu\nu}$,
and the color factor three proves (2).
Moreover $I_m\ge I_0>1/14$. The first inequality follows
because the difference of the numerator and denominator of
the first fraction in (1) is $m(1-m)(1-D_{\rm sc})\ge0$.
For the strict lower bound, put $d_\rho=1-\cos k_\rho$
and likewise for each axis. The mean of
$(d_\rho+d_\sigma)\cos^2(k_\rho/2)\cos^2(k_\sigma/2)$ is $1/4$
and its mean after multiplication by
$\sum_{\mu\ {\rm axes}}d_\mu$ is $7/8$ by the one-axis
moments $1/2,1/4,1/4$ of the filter times powers zero through
two of $d_\mu$. Strict Cauchy–Schwarz gives
$I_0>(1/4)^2/(7/8)=1/14$.

## 5. What holds at exact mass zero

Take $h=f$ and regard (3) as a matrix in both external vector
and spinor slots. For the massless law, denote the Hermitian
part of this matrix by $\operatorname{Re}$, taking the adjoint
in **all** external slots. On invertible fields
$\operatorname{Re}D^{-1}=1$. On the singular untwisted fields
the complete two-source coefficient vanishes since the kernel
has at least four complex directions by
[the adjoint index and real pairing](../joint65_20261211/overlap_current_hierarchy_dec12_second.md).
Thus representing the undivided pair by the conditional
expression on the invertible locus is exact. In this sense
$$
 \boxed{\begin{aligned}
 a^3\operatorname{Re}\big[\langle S_\mu(\bar f)S_\nu(f)^T
                                    \rangle_{0,U}C\big]
    &=\frac{a^4}{g^2}\sum_{x\ {\rm sites}}
               |f(ax)|^2 M_\mu(x)M_\nu(x)^\dagger\\
    &\longrightarrow 24 I_0\,\mathcal P_{\mu\nu}
                        \int_{\mathbb R^4}|f(X)|^2\,d^4X .
 \end{aligned}}                                                       \tag{5}
$$
Convergence of the difference is in every fixed
$L^r(\mathbb P_0)$ by clovers (3) at offset zero. This is the
physical subvolume version of [the chiral contact](chiral_supercurrent_contact.md).
For a fixed axis the limiting spin trace is $72 I_0\int|f|^2$.
The statement also controls integrals of the Hermitian part
against any common bounded gauge multiplier. For complex
multipliers take the Hermitian part **before** multiplication.

Equation (5) gives no control of the remaining anti-Hermitian
part at zero mass below $t_0$. Nor does the two-row vanishing on
singular fields hold for the four-current coefficient. Those
sectors remain part of the unmodified hierarchy.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
