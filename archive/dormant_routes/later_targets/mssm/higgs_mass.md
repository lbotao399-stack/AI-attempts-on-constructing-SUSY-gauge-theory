# The top-Yukawa contribution to the Higgs mass

Keep a single superpotential coupling $y_t$ between $H_u$, the third-generation quark doublet and the up-type singlet. Set the gauge couplings, the Higgs bilinear coupling and the soft terms to zero. In a constant neutral background $H_u^0$, choose the quark mass $m=y_tH_u^0$ real by a field phase. At quadratic order the background-dependent matter consists of one Dirac quark and two complex squarks per color, each with squared mass $|m|^2$. This is the gaugeless matter sector. [Martin, §§3.2 and 6.1](https://arxiv.org/abs/hep-ph/9709356)

Use nearest-neighbor squark kinetics with the ordinary scalar mass insertion and the standard massive overlap Dirac operator for this constant background. The Wilson parameter and negative Wilson mass parameter of the overlap kernel both have magnitude one in lattice units. Use the same periodic spin structure for all fields. [Overlap mass prescription](https://arxiv.org/abs/2507.16651) · [Free overlap kernel](https://arxiv.org/html/2610.09093v1#A2.SS2)

## One-loop coefficient

First use lattice units $a=1$, where $a$ is the lattice spacing. The free massless overlap matrix $D$ obeys $D+D^\dagger=D^\dagger D$. The massive matrix is

$$
D_m=D+m(1-D/2),\qquad
D_m^\dagger D_m=D^\dagger D+|m|^2(1-D^\dagger D/4).
$$

At dimensionless momentum $k$, write $d_\mu=1-\cos k_\mu$ for each of the four lattice axes and use Craig’s $M(k)$ for the Wilson mass term. Write $\omega(k)>0$ for the magnitude of the Hermitian Wilson eigenvalue. The nearest-neighbor inverse propagator is $\widehat p^{\,2}$.

$$
M(k)+1=\sum_{\substack{\mu=1,\ldots,4\\\text{lattice axes}}}d_\mu,\qquad
\widehat p^{\,2}=2(M(k)+1),\qquad
\omega(k)^2=M(k)^2+\sum_{\substack{\mu=1,\ldots,4\\\text{lattice axes}}}\sin^2 k_\mu
=1+2\sum_{\substack{1\le\mu<\nu\le4\\\text{distinct axis pairs}}}d_\mu d_\nu .
$$

The four eigenvalues of $D^\dagger D$ all equal $2(1+M(k)/\omega(k))$. Consequently the one-loop effective action per momentum and color contains $2\log(\widehat p^{\,2}+|m|^2)$ from the squarks and $-\tfrac12\log\det(D_m^\dagger D_m)$ from the Dirac quark. At $k=0$, their $|m|^4$ factors cancel for $m\ne0$ before taking $m$ to zero. At $k\ne0$, half the derivative with respect to $|m|^2$ at zero is

$$
\frac{1}{2(M(k)+1)}-\frac{\omega(k)-M(k)}{4(\omega(k)+M(k))}.
$$

**Check with the two Weyl fields.** In the free background use a holomorphic mass vertex between two dressed left Weyl fields and its conjugate vertex between the two independent antifermions. With $\gamma_5$ the chirality matrix and $P_\pm=(1\pm\gamma_5)/2$, the propagator from a right-handed source to the dressed left field is $P_-(D^{-1}-1/2)P_+$, since $(1-D/2)D^{-1}=D^{-1}-1/2$. The matrix $D^{-1}-1/2$ anticommutes with $\gamma_5$. At nonzero momentum the squared singular values of this block follow from

$$
(D^{-1}-1/2)^\dagger(D^{-1}-1/2)
=(D^\dagger D)^{-1}-1/4
=\frac{\omega(k)-M(k)}{4(\omega(k)+M(k))}\,\mathbf1 .
$$

Here $D$ is normal and $D^{-1}+(D^\dagger)^{-1}=1$. Charge conjugation pairs the two free Weyl propagators at momenta $k$ and $-k$. One insertion of each mass vertex gives the negative two-component trace of the displayed squared propagator in the effective action. This reproduces the Dirac coefficient at order $|m|^2$, including the corners where the dressed propagator vanishes. At $k=0$ the Weyl projectors are the ordinary ones and the two mass insertions and their conjugates saturate the four pairs of Grassmann variables.

**Pointwise bound.** Put $k\ne0$ modulo $2\pi$. Since $\omega(k)\ge1$, one has $\omega(k)+M(k)\ge1+M(k)>0$. The identity $\sin^2 k_\mu=2d_\mu-d_\mu^2$ and Cauchy–Schwarz on the four lattice axes give

$$
\begin{aligned}
\frac{\omega(k)-M(k)}{4(\omega(k)+M(k))}
&=\frac{\displaystyle\sum_{\substack{\mu=1,\ldots,4\\\text{lattice axes}}}\sin^2 k_\mu}
        {4(\omega(k)+M(k))^2}\\
&\le\frac{\displaystyle 2(1+M(k))-\tfrac14(1+M(k))^2}{4(1+M(k))^2}
=\frac{1}{2(1+M(k))}-\frac1{16}.
\end{aligned}
$$

Hence the half-derivative at every nonzero momentum is at least $1/16$. Equality holds at $k=(\pi,\pi,\pi,\pi)$. If the sine numerator is positive, saturation requires all $d_\mu$ equal. It also requires $\omega(k)=1$, which forces all pair products $d_\mu d_\nu$ to vanish. This would give $k=0$. If the sine numerator vanishes, equality requires all four $d_\mu=2$.

Restore $a$, let $L\ge2$ be the number of sites per direction and let $\delta m_{H_u}^2$ denote the coefficient of $|H_u^0|^2$ in the one-loop effective action divided by physical volume $(La)^4$. There are $L^4-1$ nonzero momenta and three colors. For $y_t\ne0$,

$$
\frac{a^2\,\delta m_{H_u}^2}{|y_t|^2}>
\frac38\left(1-\frac1{L^4}\right).
$$

The momentum average has an ordinary infinite-volume limit. At fixed $k$, suppress the argument of $M$ and $\omega$. Cauchy–Schwarz in the expression for $\omega^2-1$ gives $0\le\omega-1\le3(1+M)^2/8$. The half-derivative is

$$
\frac14+\frac{M(1-\omega)}{2(1+M)(\omega+M)}
\le
\begin{cases}
1/4,&M\ge0,\\
7/16,&-1<M<0,
\end{cases}
$$

using $\omega+M\ge1+M$. The integrand is bounded and continuous except possibly at the origin. The periodic momentum sums therefore converge to its integral over $[-\pi,\pi]^4$ with measure $d^4k/(2\pi)^4$. The dimensionless infinite-lattice mass coefficient is strictly larger than $3/8$ because the pointwise lower bound is strict on an open set of positive measure.

## Exact value on two sites per direction

At each nonzero periodic momentum, $j\in\{1,2,3,4\}$ components equal $\pi$. Then $aD=2\mathbf1$, the overlap mass insertion vanishes, and $a^2\widehat p^{\,2}=4j$. Relative to its $m\to0$ limit after zero-mode cancellation, the full background-dependent Gaussian effective action is

$$
\Gamma_1(m)-\Gamma_1(0^+)
=6\sum_{\substack{j=1,\ldots,4\\\text{momentum shells}}}
\binom4j\log\left(1+\frac{a^2|m|^2}{4j}\right).
$$

Dividing its quadratic coefficient by the physical volume gives

$$
\frac{a^2\,\delta m_{H_u}^2}{|y_t|^2}
=\frac6{16}\left(1+\frac34+\frac13+\frac1{16}\right)
=\frac{103}{128}.
$$

At the next two lattice sizes, rational enclosures give

$$
\frac{737916}{10^6}
<\left.\frac{a^2\delta m_{H_u}^2}{|y_t|^2}\right|_{L=3}
<\frac{737917}{10^6},\qquad
\frac{728081}{10^6}
<\left.\frac{a^2\delta m_{H_u}^2}{|y_t|^2}\right|_{L=4}
<\frac{728082}{10^6}.
$$

In a matching prescription with vanishing renormalized Higgs soft mass, the bare mass counterterm cancels this positive one-loop contribution. The result concerns the specified constant-background discretization and this single Yukawa coupling. The gauge, nonconstant-background and other Yukawa contributions enter the full MSSM matching separately. [Exact replay](higgs_mass.py)
