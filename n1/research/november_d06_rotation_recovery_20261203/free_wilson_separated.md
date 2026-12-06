# Pointwise free Wilson comparison for separated physical spinor tests

Fix a physical mass $M>0$ and $0<aM\le1$. On the infinite isotropic Wilson lattice take bare dimensionless mass $m_0=aM$ and $r=1$. Write $z=x-y\in a\mathbb Z^4$, $S_a(z)=a^{-3}(D^{-1})_{xy}$ and $S_M(z)$ for the continuum Euclidean Dirac Green kernel. In these conventions $D$ acts by forward shifts on the second endpoint and $\langle\chi\chi^TC\rangle=D^{-1}$. We prove an $O(a)$ operator-norm comparison uniformly on $|z|\ge d>0$, with the spin and momentum of all four directions retained. This is the free supplier for the original-measure comparison. It controls genuinely separated fermions at fixed physical mass.

## Resolvent difference and cutoffs

Put $\Gamma(v)=\sum_\mu\gamma_\mu v_\mu$ for Hermitian Euclidean Clifford matrices, $w(q)=\sum_\mu(1-\cos q_\mu)$ and $s_\mu(q)=\sin q_\mu$. For $p$ in the physical Brillouin zone let
\[
 D_a(p)=M+w(ap)/a+i\Gamma(s(ap))/a,\quad
 D_c(p)=M+i\Gamma(p),\qquad Q_a=D_a^{-1},\quad Q_c=D_c^{-1}.
\]
With phase $e^{ip\cdot z}$ the inverse Fourier transform of $Q_a$ over this zone with measure $dp/(2\pi)^4$ is exactly $S_a(z)$. The inverse Fourier transform of $Q_c$ on $\mathbb R^4$ defines $S_M$. Fix any radial smooth cutoff $0\le\zeta\le1$ equal to one on $|q|\le1/2$ and zero on $|q|\ge1$. Split each transform with $\zeta(ap)$ and $1-\zeta(ap)$.

For the low part set $\rho=M+|p|$. On $|ap|\le1$ one has $\|Q_a\|,\|Q_c\|\le3/\rho$: the singular values of $D_a$ equal $\sqrt{(M+w/a)^2+|s/a|^2}$ and $|s(ap)|\ge2a|p|/\pi$. For a pure derivative $\partial$ in any one momentum direction and $j\ge1$,
\[
 \|\partial^j D_a\|,\|\partial^j D_c\|\le 2^j\rho^{1-j}.
\]
Indeed the lattice derivatives have norm at most $2a^{j-1}$ and $a\rho\le2$. For $E=D_a-D_c$ and $j\ge0$ we also have
\[
 \|\partial^j E\|\le 2^{j+1}a\rho^{2-j}.
\]
At $j=0$ use $w(ap)/a\le a|p|^2/2$ and $|s(ap)/a-p|\le a^2|p|^3/6$. At $j=1$ use $|\sin t|\le |t|$ and $1-\cos t\le t^2/2$. Higher derivatives use the same trigonometric bound $2a^{j-1}$.

Define $A_0=3$ and $A_j=3\sum_{l=1}^j{j\choose l}2^l A_{j-l}$ up to $j=5$. Differentiating $D Q=I$ proves $\|\partial^j Q\|\le A_j\rho^{-1-j}$ for both resolvents. The identity $Q_a-Q_c=-Q_a E Q_c$ therefore yields
\[
 \|\partial^j(Q_a-Q_c)\|\le a\rho^{-j}D_j,\qquad
 D_j=\sum_{l+n+k=j}\frac{j!}{l!n!k!}A_l2^{n+1}A_k.
\]
With $c_j=\max_\mu\sup|\partial_\mu^j\zeta|$ and $c_0=1$, the fifth derivative of the low difference has $L^1(dp)$ norm bounded by
\[
 a C_{\rm low}\,\frac{\pi^2}{2M},\qquad
 C_{\rm low}=\sum_{j=0}^5{5\choose j}c_j2^jD_{5-j}.
\]
Here $\int_{\mathbb R^4}(M+|p|)^{-5}dp=\pi^2/(2M)$. The two inverse factors in the resolvent identity ensure the extra power of $a$ survives integration.

## High momenta and explicit rate

In the high lattice transform change variables to $q=ap$. The prefactor is $a^{-3}$ and the multiplier is $(1-\zeta(q))(aM+w(q)+i\Gamma(s(q)))^{-1}$. Wherever $1-\zeta$ or one of its nonzero derivatives is supported, $w(q)\ge 2|q|^2/\pi^2\ge1/(2\pi^2)$ on $[-\pi,\pi]^4$. Set $H_0=2\pi^2$ and $H_j=2H_0\sum_{l=1}^j{j\choose l}H_{j-l}$. The inverse-derivative recurrence bounds each pure derivative of order $j\le5$ by $H_j$ there. Thus its cutoff multiplier has fifth derivative $L^1(dq)$ norm at most
\[
 C_{\rm lat}=(2\pi)^4\sum_{j=0}^5{5\choose j}c_j H_{5-j}.
\]
For the high continuum multiplier use $(aM+i\Gamma(q))^{-1}$ in the same variables. The pure derivative of its inverse-symbol function has norm at most $k!|q|^{-1-k}$ at order $k$ because the Dirac symbol is linear. A fifth derivative bound for its cutoff multiplier is
\[
 C_{\rm con}=5!\int_{|q|\ge1/2}|q|^{-6}dq+
 \sum_{j=1}^5{5\choose j}c_j(5-j)!
 \int_{1/2\le|q|\le1}|q|^{-6+j}dq.
\]
All constants are finite and independent of $a,M$. For $z\ne0$, choose a coordinate $|z_\mu|\ge|z|/2$. Five integrations by parts in that coordinate give
\[
 \boxed{\displaystyle
 \|S_a(z)-S_M(z)\|_{\rm op}
 \le \frac{(2/|z|)^5}{(2\pi)^4}
 \left[\frac{\pi^2 C_{\rm low}}{2M}a+
             (C_{\rm lat}+C_{\rm con})a^2\right].}
 \tag{1}
\]
The high lattice multiplier is periodic, and its Fourier index $z/a$ is integral, so the boundary terms cancel. For the high continuum multiplier insert a cutoff on a ball of radius $L$, integrate, and send $L$ to infinity. Each derivative error on the cutoff annulus is $O(L^{4-1-5})$ in $L^1$, and the fifth derivative tail tends to zero. This also justifies the Fourier expression away from $z=0$ without an unproved absolute-convergence assumption on $Q_c$ itself. No estimate at a coincident point or uniform small-$M$ rate is used.

## Local cubic gluinos and arbitrary separated tests

Take the ordered local singlets $B=\epsilon_{abc}\chi^a\chi^b\chi^c/6$ and $\bar B$ with reverse order of the three $\chi^TC$ rows as in the paired source convention. Their spin index space is $V=\operatorname{Sym}^3(\mathbb C^4)$. Here the fields are the propagating gluinos themselves. At free links every on-site contraction is color diagonal and is killed by the local epsilon. Each surviving contraction joins the two sites. For each permutation the color epsilon contraction, divided by $6^2$, contributes $1/6$ after the Wick sign. Consequently the physically scaled pair $a^{-9}\langle B(x)\bar B(y)\rangle$ equals $S_a(z)^{\otimes3}|_V$. If the cubic sources are multiplied by additional scalar renormalizations, the absolute product scales all bounds. [Ordering and color conventions](cubic_contact.md)

On $|z|\ge d>0$, $S_M(z)$ is smooth and bounded. For example, $S_M=(-\Gamma(\partial)+M)G_M$ with the scalar Yukawa kernel
\[
 G_M(z)=\int_0^\infty(4\pi t)^{-2}e^{-M^2t-|z|^2/(4t)}dt>0 .
\]
In particular $\operatorname{tr}S_M(z)=4M G_M(z)>0$ and $S_M(z)^{\otimes3}|_V$ is a nonzero matrix. The latter follows by choosing a spin vector whose image under $S_M(z)$ is nonzero and taking its symmetric cube. With $\epsilon_a(d)$ the right side of (1) at $|z|=d$ and $P_d=\sup_{|z|\ge d}\|S_M(z)\|$, telescoping bounds the pair error in operator norm by $3\epsilon_a(d)(P_d+\epsilon_a(d))^2$.

Let $F(x,y)$ be any compact smooth test valued in endomorphisms of $V$, supported on $|x-y|\ge d$, with both projections in a ball of radius $H$ about the rotation center. The continuum integrand $g_F(x,y)=\operatorname{tr}_V(S_M(x-y)^{\otimes3}|_V F(x,y))$ is smooth with compact support. A spin lift $S$ acts on $F$ by conjugation by $S^{\otimes3}|_V$ and pullback by $R^{-1}$ in both arguments. The continuum Dirac symbol intertwines this lift, hence $g_{F^S}(x,y)=g_F(R^{-1}x,R^{-1}y)$. For each of the two orientations the physical pairing error against the continuum integral is at most
\[
 (2H+a)^8\sup\|F\|_1\,
 3\epsilon_a(d)(P_d+\epsilon_a(d))^2
 + (a/2\pi)^{2s}
 \sum_{k\in\mathbb Z^8\setminus\{0\}}|k|^{-2s}
 \|(-\Delta_{x,y})^s g_F\|_1,\qquad s>4
\]
for integer $s$, by pointwise comparison and Poisson summation on both variables. Twice this bound controls the arbitrary-rotation defect. The test can have arbitrary angular dependence. The same argument applies to fixed products of cross-contractions on uniformly separated configurations. General composite fields with surviving self-contractions require their actual contact subtractions. Passing this free comparison to a non-flat signed measure requires a separate estimate on that measure.

## The first correction is covariant: a second-order angular bound

The difference from the continuum kernel in (1) includes an isotropic Wilson correction. It cancels in a rotation comparison. Put $W_1(p)=|p|^2I/2$ and
\[
 Q_1=-Q_cW_1Q_c=\tfrac12|p|^2\partial_M Q_c,\qquad
 S_1(z)=-\tfrac12\Delta_z\partial_M S_M(z).
\]
The continuum distribution $S_1$ is smooth off the origin by the heat integral above, and intertwines the spin lift. This comparison uses its full Fourier symbol; no removal of a short-distance distribution inside a separated test is necessary.

For completeness, on $|ap|\le1$ and $0\le j\le6$,
\[
 \|\partial^j(E-aW_1)\|\le2^{j+1}a^2\rho^{3-j}.
\]
For $j=0$ use $|1-\cos u-u^2/2|\le|u|^4/24$ and $|\sin u-u|\le|u|^3/6$. At $j=1,2$ differentiate the displayed sine and cosine remainders and use $|1-\cos u|\le u^2/2$, $|\sin u|\le |u|$. At $j\ge3$ use $2a^{j-1}$ and $a\rho\le2$. The exact second resolvent identity is
\[
 Q_a-Q_c-aQ_1=-Q_c(E-aW_1)Q_c+Q_a E Q_c E Q_c .
\]
Extend the earlier $A_j$ recurrence to $j=6$. The derivative bounds and Leibniz's rule give
\[
 \|\partial^j(Q_a-Q_c-aQ_1)\|\le Z_j a^2\rho^{1-j}.
\]
Explicitly, let $(L*K)_j=\sum_{l=0}^j {j\choose l}L_l K_{j-l}$, $T_j=2^{j+1}$. One may take $Z=A*T*A+A*T*A*T*A$. Including the cutoff and integrating the sixth derivative costs at most $a^2\pi^2 C'_{\rm low}/(2M)$ with $C'_{\rm low}=\sum_{j=0}^6{6\choose j}c_j2^j Z_{6-j}$.

For the two earlier high terms define $C'_{\rm lat},C'_{\rm con}$ by the previous sixth-derivative recurrences and integrals, replacing every occurrence of derivative order five by six (the continuum tail power is now $-7$). The high term from $aQ_1$ has the same $a^{-3}$ prefactor in $q$ and the extra multiplier
\[
 (1-\zeta(q))\,[-|q|^2(aM+i\Gamma(q))^{-2}/2].
\]
Write $u_0=1/2,\ u_1=u_2=1$ and $u_j=0$ thereafter, and $v_j=j!$. Before applying the cutoff its $k$th pure derivative is bounded by $T'_k|q|^{-k}$, $T'=u*v*v$, by differentiating the two resolvents and $|q|^2/2$. Thus the sixth derivative has an integral bound
\[
 C'_1=T'_6\int_{|q|\ge1/2}|q|^{-6}dq+
 \sum_{j=1}^6{6\choose j}c_j T'_{6-j}
 \int_{1/2\le|q|\le1}|q|^{-6+j}dq.
\]
For the high continuum terms a cutoff at radius $L$ in $q$ now has derivative errors bounded in $L^1$ by $O(L^{-3})$ for $Q_c$ and $O(L^{-2})$ for the bounded symbol of $Q_1$. The periodic high lattice term still has no end contributions for integer lattice index. Taking six integrations by parts in the selected coordinate gives
\[
 \boxed{\displaystyle
 \|S_a(z)-S_M(z)-aS_1(z)\|
 \le \epsilon'_a(|z|):=
 \frac{(2/|z|)^6}{(2\pi)^4}
 \left[\frac{\pi^2 C'_{\rm low}}{2M}a^2+
        (C'_{\rm lat}+C'_{\rm con}+C'_1)a^3\right].} \tag{2}
\]
This estimate uses a covariance-preserving comparison, with fixed constants independent of $a,M$ for $0<aM\le1$. In particular the first term is $O(a^2/M)$ in a running-mass application. The analogous first-order absolute comparison in (1) costs $O(a/M)$.

For the cubic pair take $P=S_M+aS_1$, use the covariant matrix $P^{\otimes3}|_V$ in the continuum test, and telescope as before. With $P'_{d,a}=\sup_{|z|\ge d}\|P(z)\|$ and $g_{F,a}=\operatorname{tr}_V(P^{\otimes3}|_V F)$, the angular defect of the free pair is bounded by
\[
 2(2H+a)^8\sup\|F\|_1\,
   3\epsilon'_a(d)(P'_{d,a}+\epsilon'_a(d))^2
 +2(a/2\pi)^{2s}\sum_{k\in\mathbb Z^8\setminus\{0\}}|k|^{-2s}
 \|(-\Delta_{x,y})^s g_{F,a}\|_1 .
\]
For fixed $M,d,H,F$ this is $O(a^2)$. In particular the last norm is bounded as $a\to0$ because $g_{F,a}$ is a polynomial of degree at most three in $a$ with smooth compactly supported coefficients. For varying $M$ the displayed norms, as well as the explicit $M^{-1}$, must be retained or bounded separately. The physical continuum limit remains the nonzero $S_M^{\otimes3}|_V$, with absolute convergence rate (1).

## A fixed physical infrared split removes the mass loss

For $0<M\le M_*$, $aM\le1$ and $0<a\le1$ in fixed physical units, both comparisons improve to uniform $O_{d,M_*}(a)$ and $O_{d,M_*}(a^2)$ estimates. Use a second cutoff $\psi(p)=\zeta(p)$ at **fixed physical** momentum. Write $R_\ell=Q_a-Q_c$ for $\ell=1$ and $R_\ell=Q_a-Q_c-aQ_1$ for $\ell=2$. The low estimates just proved have the form
\[
 \|\partial^j R_\ell\|\le K_{\ell,j}a^\ell \rho^{\ell-1-j}
 \quad (0\le j\le k_\ell=4+\ell)
\]
with $K_{1,j}=D_j$ and $K_{2,j}=Z_j$. Direct absolute integration of $\psi(p)\zeta(ap)R_\ell$ costs at most $\operatorname{vol}(B_1)K_{\ell,0}a^\ell (M_*+1)^{\ell-1}$ in the unnormalized Fourier integral. This avoids differentiating through momenta of order $M$. On $(1-\psi)\zeta(ap)R_\ell$ use the preceding $k_\ell$ integrations by parts. If no derivative hits $1-\psi$, the radial integral of $\rho^{-5}$ is now bounded by
\[
  \int_{|p|\ge1/2}|p|^{-5}\,dp=4\pi^2.
\]
For every term with derivatives on $\psi$ the momentum lies in the fixed annulus $1/2\le|p|\le1$, where $1/2\le\rho\le M_*+1$. Every remaining factor is bounded by the same derivative recurrences, with at most a constant depending on $M_*,\zeta$. The previously estimated high terms are already independent of $M$. This proves the two uniform rates. In particular a conservative explicit bound for each comparison is obtained by adding the direct ball cost, the earlier high costs, and
\[
 (2/d)^{k_\ell}a^\ell\left[
 4\pi^2 L_{\ell,k_\ell}
 +\operatorname{vol}(B_1)
 \sum_{i=1}^{k_\ell}{k_\ell\choose i}c_i
 L_{\ell,k_\ell-i}
 \max\!\left((1/2)^{i-5},(M_*+1)^{i-5}\right)\right],
 \qquad
 L_{\ell,j}=\sum_{b=0}^j{j\choose b}c_b2^b K_{\ell,j-b},
\]
then dividing the total by $(2\pi)^4$. In the high costs use $(2/d)^{k_\ell}a^{k_\ell-3}$ times the indicated high constants. Numerical boundaries at $p=0$ play no role in these integrals.

The continuum seminorms used in the two-point cubature also remain bounded as $M\downarrow0$. For a position derivative of total order $j$, insert the corresponding monomial in $p$ in the continuum multiplier. In $|p|\le1$ use $\|Q_c\|\le1/|p|$ and $\|Q_1\|\le1/2$, both integrable against $|p|^j$. On $|p|\ge1/2$ use $j+6$ integrations by parts in a coordinate with $|z_\mu|\ge d/2$. The pure momentum derivative bounds above give integrable tails $O(|p|^{-7})$ for the first symbol and $O(|p|^{-6})$ for the second after including the monomial. The fixed cutoff annulus is bounded. This is uniform at every fixed $j$. The same proof applied to $Q_c(M)-Q_c(0)=-M Q_c(M)Q_c(0)$ gives an $O_{d,j}(M)$ difference, since the absolute low bound is $M|p|^{j-2}$ and the differentiated high tails are integrable. Thus the free propagator tends to the massless value
\[
 S_0(z)=\Gamma(z)/(2\pi^2|z|^4)\quad(z\ne0)
\]
by the massless scalar Green function $1/(4\pi^2|z|^2)$ and $S_0=-\Gamma(\partial)G_0$. This matrix is invertible at nonzero $z$. Consequently the separated free cubic pair has a nonzero massless limit, its absolute error to that limit is $O_{d,F,M_*}(a+M)$, and its arbitrary-rotation defect is $O_{d,F,M_*}(a^2)$ along any such $M=M(a)\downarrow0$. The finite interacting measure comparison still has its own mass-dependent bounds.

## A nonzero separated angular coefficient

The second-order angular estimate is sharp. Write $p^{[3]}=(p_\mu^3)_\mu$, $V(p)=-i\Gamma(p^{[3]})/6$ and
\[
 Q_2=W_1^2 Q_c^3-Q_cVQ_c,\qquad S_2=\mathcal F^{-1}Q_2 .
\]
For fixed positive separation, uniformly for $0<M\le M_*$ as above,
\[
 S_a=S_M+aS_1+a^2S_2+O_{d,M_*}(a^3). \tag{3}
\]
Here are the additional estimates needed for (3). In $|ap|\le1$ the Taylor remainders give $\|\partial^j(E-a W_1-a^2V)\|\le C_j a^3\rho^{4-j}$ for $j\le7$. For $j\le3$ expand the sine and cosine and their derivatives through the displayed powers. For $j\ge4$ use $2a^{j-1}$ and $a\rho\le2$. The exact residual of the inverse expansion is the sum
\[
 \begin{split}
 &-Q_c(E-aW_1-a^2V)Q_c
 +Q_c(E-aW_1)Q_c E Q_c\\
 &\quad+Q_c(aW_1)Q_c(E-aW_1)Q_c
 -Q_a E Q_c E Q_c E Q_c .
 \end{split}
\]
The same derivative product estimates bound its $j$th derivative by $C'_j a^3\rho^{2-j}$, in particular by $C'_7 a^3\rho^{-5}$ for $j=7$. Estimate the fixed physical infrared ball directly, and integrate the remaining low part by parts seven times, as in the preceding section. The extra high continuum term has prefactor $a^{-3}$ under $q=ap$ and a multiplier of order one in $q$: both $|q|^4(aM+i\Gamma(q))^{-3}/4$ and $(aM+i\Gamma(q))^{-1}i\Gamma(q^{[3]})(aM+i\Gamma(q))^{-1}/6$ have derivatives bounded by $C_j|q|^{1-j}$ on $|q|\ge1/2$. Their seventh derivatives are integrable; a radius-$L$ cutoff introduces $O(L^{-2})$ in their derivative integrals. The other high terms satisfy the stronger previous symbol bounds, and the lattice boundary cancels by periodicity. Thus the high cost is $O_d(a^4)$. This proves (3), including the uniformity needed for $M=M(a)\downarrow0$. The same fixed physical split and dominated convergence give $S_2(M)\to S_2(0)$ with all derivatives on compact separated sets: the low symbols are $O(|p|)$ uniformly, and high derivatives after position differentiation and sufficiently many integrations by parts are integrable uniformly.

For a rotation $R$ with lift $S$, let $h(p)=R^{-1}(Rp)^{[3]}-p^{[3]}$. The real-space angular difference $S^{-1}S_2(Rz)S-S_2(z)$ has Fourier symbol
\[
 A_M(p)=\tfrac i6 Q_c(p)\Gamma(h(p))Q_c(p).
 \tag{4}
\]
The term $W_1^2 Q_c^3$ cancels for every $R$. Use a $45$-degree rotation in the $1,2$ plane. Writing $x=p_1,y=p_2$, its $h$ is
\[
 h_1=(-x^3+3xy^2)/2,\qquad h_2=(3x^2y-y^3)/2,\qquad h_3=h_4=0 .
\]
For $M>0$, (4) is nonzero for some $p$, is $O(|p|^3)$ near zero and is $O(|p|)$ at infinity. It cannot be a polynomial. A distribution supported at one point has polynomial Fourier transform, so the smooth angular coefficient is nonzero at some separated displacement. Passing to the cubic retains it. For every nonzero matrix $P$, the derivative of $P\mapsto P^{\otimes3}|_V$ is injective: applied to $v^{\otimes3}$ it yields three times the symmetric product of $Pv,Pv,Bv$ in direction $B$. Multiplication by a nonzero square in the symmetric algebra is injective. If the derivative vanishes, $Bv=0$ on the dense set $Pv\ne0$, hence $B=0$. Here $P=S_M(z)$ is nonzero for every $z\ne0$.

At $M=0$ formula (4) yields an **explicit separated** coefficient. Clifford multiplication gives
\[
 A_0(p)=-\tfrac i6\left[
 \frac{2(p\cdot h(p))\,\Gamma(p)}{|p|^4}
 -\frac{\Gamma(h(p))}{|p|^2}\right].
\]
In four dimensions the inverse transforms of $|p|^{-2}$ and the inverse biharmonic symbol are $G=1/(4\pi^2|z|^2)$ and $H=-\log |z|/(8\pi^2)$; indeed $-\Delta H=G$ as distributions and $-\Delta G=\delta_0$. The additive constant in $H$ is killed by the derivatives. Equivalently its tempered Fourier finite part of $|p|^{-4}$ multiplied by any degree-five numerator here equals the locally integrable ordinary product. With $z=r e_1$, $r>0$, the first spin component of the inverse transform is
\[
 -\tfrac13(\partial\cdot h(\partial))\,\partial_1 H
 -\tfrac16 h_1(\partial)G
 =-\frac{5}{\pi^2 r^5}.
\]
For the constants, applying $(\partial\cdot h(\partial))\partial_1$ to $\log |z|$ gives $-96/r^5$, while $h_1(\partial)(|z|^{-2})=24/r^5$. The remaining spin components vanish by parity on this axis. Therefore at $z=r e_1$ the angular difference is $-5\gamma_1/(\pi^2r^5)$, or $-10 S_0(z)/r^2$. The cubic angular coefficient at this displacement is $-30S_0(z)^{\otimes3}|_V/r^2$. For a unit $\gamma_1$ eigenvector of eigenvalue $+1$ cubed, its matrix element is $-15/(4\pi^6 r^{11})$.

The first two terms of (3) are exactly rotation covariant. In the cube, the terms with two first-order factors are covariant as well. All finite continuum comparison terms are smooth off the diagonal; their fixed-order test quadrature errors are $o(a^2)$ by Poisson summation, uniformly for the stated masses. By continuity, choose a nonnegative product of smooth bumps in disjoint endpoint balls whose displacements are close to $re_1$, times the rank-one spin polarization just given. For this **fixed compact separated physical test** the free cubic rotation defect is $a^2 c_F+o(a^2)$ with $\operatorname{Re}c_F<0$ along any $M(a)\downarrow0$ in the stated range. At fixed $M>0$ choose a bump around a point and polarization detected by (4) instead. Any original signed-measure comparison that is $o(a^2)$ for this source and its rotated copy transfers this sharpness; a larger comparison error only gives its corresponding upper estimate. [Exact coefficient check](verify_free_angular.py)
