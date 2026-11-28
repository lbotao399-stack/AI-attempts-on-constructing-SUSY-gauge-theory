# A size-uniform gauge estimate with an exactly massless gluino

Take the periodic $N^4$ fine lattice with $N$ divisible by three and $V=N^4$. Use the fundamental-admissible $SU(2)$ links, the matched gauge exponent $S_g/g^2$ with bare coupling $g>0$, and the positively oriented **massless** adjoint gluino at zero component angles. Let $Z_0(g)$ be the integral with probability Haar measure on each link. Write $Z_0(g;\mathbf1)$ for its conditional integral at the three-to-one coarse vacuum with the [conditional Haar normalization](gauge_spacing.md). The number of real free coordinates in the latter after tree gauge fixing is $d=(80/9)V$.

**Proposition.** There are constants $b,B,C,g_0>0$ independent of $N$ such that for $0<g\le g_0\le1$,

$$
\begin{aligned}
 Z_0(g)&\ge(bg)^{12V}(g/N)^{60},\\
 Z_0(g;\mathbf1)&\ge(bg)^d(g/N)^{60},&
 Z_0(\sqrt2 g;\mathbf1)&\le(Bg)^d .
\end{aligned}
$$

In particular the expectation under the full massless probability obeys

$$
\boxed{\displaystyle
\frac{\langle S_g\rangle_{g,0}}V\le Cg^2(1+|\log g|).}
$$

The left hand side is also the expected positive matched gauge energy in any specified fine cell in lattice units. For the free fine link logarithms $u$ on the coarse vacuum fiber the stronger estimate is

$$
\frac{\langle\|u\|_2^2\rangle_{g,0;\,\pi U=\mathbf1}}d
\le Cg^2\left[1+\frac{|\log g|+\log N}{V}\right].
$$

## 1. A dimension-independent one-variable inequality

Suppose $f$ is holomorphic in a neighborhood of the closed disk $|z|\le3$, with $\sup |f|\le M$ there and $a=|f(0)|>0$. Then

$$
\int_{1/2}^1|f(x)|\,\mathrm dx\ge 2^{-21}a^{10}M^{-9}.
$$

Choose the smallest positive integer $n$ with $2^n\ge2M/a$. Interpolate at the $n+1$ points $x_j=1/2+j/(2n)$, $0\le j\le n$. At $z=0$ the Cauchy integral remainder on $|\zeta|=3$ has modulus at most $M2^{-(n+1)}$ because the product of the $x_j$ is at most one, each $|\zeta-x_j|\ge2$, and the normalized arc integral of $|\mathrm d\zeta/\zeta|$ is one. The sum of the absolute Lagrange weights at zero is at most

$$
\sum_{\substack{0\le j\le n\\\text{interpolation nodes}}}
 \frac{(2n)^n}{j!(n-j)!}
=\frac{(4n)^n}{n!}\le(4e)^n\le16^n\le(4M/a)^4 .
$$

Here $\log n!\ge\int_1^n\log x\,\mathrm dx$ gives the factorial bound. Thus the maximum $s$ of $|f|$ on $[1/2,1]$ is at least $a^5/(512M^4)$. The Cauchy derivative bound on this real interval is $M$, using circles of radius one. From a maximizer one can move a distance $s/(4M)\le1/4$ to one side inside the interval while retaining $|f|\ge s/2$. Integration gives $s^2/(8M)$ and proves the inequality. The exponent ten is sufficient for the partition estimate.

## 2. A holomorphic site Pfaffian on radial lines of link logarithms

The [Schur identity with zero modes](fermion_refinement.md) writes the massless weight as the product of the gapped factor $\mathcal W(L)$ and the nonnegative finite Pfaffian

$$
f(U)=\frac{\operatorname{Pf}(CD[U])}{\operatorname{Pf}(2C)},\qquad
L=\not D+2B^\dagger B,\qquad D=2\mathbf1-4BL^{-1}B^\dagger .
$$

Here $C$ is charge conjugation on the $12V$ site spinors and $B$ is the smooth covariant average. The heat estimates give $e^{-CV}\le\mathcal W(L)\le e^{CV}$ on all real admissible configurations. The bound on $L^{-1}$ also gives $|f|\le e^{CV}$ there.

Near the flat link field, for logarithms of sufficiently small **complex** supremum norm, $D$ is holomorphic with $\|D\|\le C$ independently of $V$. The real-adjoint embedding in Craig's construction has real orthogonal transport on the real slice. On complex lines the adjoint of a real-analytic matrix family is continued as $M(\bar z)^\dagger$, which is holomorphic in $z$. In the link logarithms the complex exponential, the finite path products, the polar inverse square roots and the contour resolvents therefore extend on a uniform small ball. The supports and sizes of the local matrix blocks and their first spatial derivatives are bounded. In the polar identification with the flat bundle the connection changes by at most $C$ times the link sup norm, also as a bounded perturbation of $\not\partial$. The short radial transports in $B$ have the same bound by their ordered integral series. Row and column bounds for the averaging kernels give operator-norm control of the two block maps and of $B^\dagger B$ with the same volume independence. The vacuum $L$ has a volume-independent inverse bound, so its inverse extends by a Neumann series. The transpose identity for $CD$ continues from the real slice. As a polynomial in that skew matrix the site Pfaffian is holomorphic, with $|f|\le e^{CV}$ by its determinant square and the operator-norm bound. Complex values are only used to estimate a real positive integral. [Craig, Appendix A](https://arxiv.org/html/2610.09093v1#A1) · [Uniform Dirac block](flat_background_block.md) · [Witten's real-background prescription](https://arxiv.org/html/2611.05051v1#S2.SS2)

## 3. A lower bound at one real field

Let $D_0$ denote the site operator at identity links. On a nonzero momentum $k$ in the fine lattice Brillouin zone its inverse is $\mathbf1/2+B\not\partial^{-1}B^\dagger$ on the Bloch fiber. The continuum momenta in that fiber are $k+2\pi l$ with integer $l$, and $\|B\|\le1$. Choosing $k$ in $[-\pi,\pi)^4$ gives a lower bound of $(2/3)\min(1,|k|)$ for each of its twelve singular values. On the orthogonal complement of the twelve constant modes the inverse norm is thus bounded by $CN$. The determinant on this complement has modulus at least $e^{-CV}$. Indeed for $0<r\le1$ the number of nonzero lattice momenta of length below $r$ is at most $(3Nr/(2\pi))^4$. When $Nr/(2\pi)<1$ there are none. Otherwise enclose the integer frequencies in a cube. Integrating this count for $r=e^{-s}$ over $0\le s<\infty$ bounds the sum of $-\log\min(1,|k|)$ by $(3N/(2\pi))^4/4$.

For the full integral take links $\exp(tT_\mu)$ in directions $\mu=1,2,3$ and the identity in direction four, with $T_\mu$ the three anti-Hermitian Pauli generators. For the conditional integral set the same rotations only on links off the coarse edge paths, so $\pi U=\mathbf1$. In both cases the Taylor remainder after the first derivative of $D$ is bounded in operator norm by $Ct^2$, uniformly by §2. On the constant-spin subspace this first derivative is $\alpha d(A)$ for $A=(T_1,T_2,T_3,0)$, with $\alpha=1$ for the full test field and $\alpha=26/27$ for the conditional one. This follows from the mean first variation of the reconstructed connection. The project calculations give $\det d(A)=16$ and hence a fixed positive minimum singular value. [Zero-mode lift](gauge_spacing.md) · [Spin matrix](constant_quartic.md)

Choose $t=cg/N$ with one sufficiently small $c>0$. The perturbation times the vacuum complementary inverse has norm at most $CNt<1/2$. The perturbed complementary block then has inverse norm at most $CN$ and determinant modulus at least $2^{-(12V-12)}$ times the vacuum complementary modulus. This follows by factoring the two complementary matrices and bounding the singular values of the relative matrix below by $1/2$. In the Schur complement on the constant subspace the product of the two off-diagonal perturbations and the complementary inverse costs at most $CNt^2$. Its difference from $\alpha t d(A)$ has norm at most $C(1+N)t^2$, so each of its twelve singular values is bounded below by $c' t$ after the same choice of $c$. At this real field,

$$
f(U)=2^{-6V}|\det D[U]|^{1/2}\ge e^{-CV}t^6 .
$$

In the conditional construction pass to tree gauge. The necessary site rotations are products along paths of length at most eight. They fix all coarse roots and preserve $f$. The resulting free link logarithms remain bounded in sup norm by $Ct$.

## 4. Integrating in all real gauge directions

In the independent real link logarithms take the cube of coordinate half-width $g$ centered at the preceding field. For the full gauge integral its dimension is $12V$, and on the coarse vacuum fiber it is $d$. On the latter the tree links and the last link of each coarse edge are fixed to the identity. Denote the dimension in either case by $D_{\rm real}$. All real links in the cube are admissible for small enough $g_0$, and $S_g\le CVg^2$ there by the [curvature map bound](vacuum_gauge_integral.md). Every independent Haar Jacobian is bounded below by a positive constant in these coordinates.

Write a radius of the cube as its center plus $z$ times a displacement to one face. For $|z|\le3$ this is in the uniform complex ball of §2, so the site Pfaffian obeys $M=e^{CV}$ in §1 on every such line. Its value at the common center is at least $e^{-CV}t^6$. The integral on the real radial interval $[1/2,1]$ is at least $e^{-CV}t^{60}$ by §1 and positivity on real links.

Partitioning the cube into the pyramids over its faces gives radial probability density $D_{\rm real}r^{D_{\rm real}-1}\,\mathrm dr$ when the face directions are sampled with the normalized cone measure. This density is at least $2^{-D_{\rm real}}$ on $1/2\le r\le1$. Multiplying by the cube volume $(2g)^{D_{\rm real}}$, the Haar lower bound, the gapped gluino lower bound and the gauge factor gives the two claimed partition lower bounds, absorbing constants exponential in $V$ into $b^{D_{\rm real}}$. There is a single factor $(g/N)^{60}$ for the entire lattice.

For the upper partition bound on the vacuum fiber use $S_g\ge c\|u\|_2^2$ on the whole fiber and the uniform upper bound $e^{CV}$ for the full massless weight. On the full domain it suffices to use $S_g\ge0$ and unit Haar volume. The exponential moment of $S_g/(2g^2)$ is the corresponding ratio $Z_0(\sqrt2g)/Z_0(g)$, also conditionally at fixed coarse identity. Jensen's inequality proves both expectation bounds, using $\log N/V\le1$. Translation invariance of the full integral gives the cell statement by the positive decomposition of $S_g$. For any fixed physical period $\ell$ and $g^2=K/\log N$ with $K>0$, the fine spacing $\ell/N$ vanishes and the dimensionless gauge energy per site tends to zero with $m=0$ at every lattice.

The bound controls this observable and the partition normalization. The fine-volume remainder in the exact $g^6$ asymptotic on the coarse vacuum fiber, joint correlations at fixed physical distances, and the supersymmetry master equation for their limiting physical measure are separate estimates. [Interpolation, determinant and normalization checks](massless_partition_bound.py)
