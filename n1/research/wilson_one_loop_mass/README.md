# The one-loop bare Wilson gluino mass

Take the ordinary $SU(2)$ plaquette action $2\sum_{p,\,\mathrm{plaquettes}}(2-\operatorname{tr}_{\mathbf2}U_p)/g^2$ and the unclovered adjoint Majorana operator of the Wilson packet. The dimensionless bare mass $m$ enters as $D_W(m)=D_W(0)+m$, with hopping parameter $\kappa=1/[2(m+4)]$. In infinite-volume perturbation theory let $m_{\rm crit}$ solve the vanishing scalar inverse-gluino-propagator condition at zero momentum, order by order about $m=0$. The symbol $[g^2]$ extracts its coefficient of $g^2$. [Project Wilson mass convention, eqs. (1)–(4)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3a1ef24/n1/research/stage30_20261124/wilson/axial_mass/thermal_mass_endpoint.md)

For dimensionless loop momentum $k\in[-\pi,\pi]^4$, write $\widehat k_\mu=2\sin(k_\mu/2)$ on the four orthonormal Euclidean lattice axes, $\widehat k^2=\sum_{\mu,\,\mathrm{axes}}\widehat k_\mu^2$, and

$$
W(k)=\sum_{\mu,\,\mathrm{axes}}(1-\cos k_\mu)=\frac{\widehat k^2}{2},\qquad
F(k)=\sum_{\mu,\,\mathrm{axes}}\sin^2 k_\mu+W(k)^2.
$$

Then

$$
[g^2]m_{\rm crit}=-2\int_{[-\pi,\pi]^4}\frac{d^4k}{(2\pi)^4}
\left(\frac{1}{\widehat k^2}+\frac{2}{F(k)}\right)<-\frac9{20}.
$$

**Calculation.** The free symbol is $D_W(0;k)=i\sum_{\mu,\,\mathrm{axes}}\gamma_\mu\sin k_\mu+W(k)$, where the Hermitian Euclidean Dirac matrices anticommute along distinct axes and square to the identity. Its inverse has numerator $D_W(0;k)^\dagger$ and denominator $F(k)$. Expand the link as $\exp(igA_\mu)$ with the gauge field at its midpoint. Between momenta $0$ and $k$ the linear coefficient of the Wilson hopping operator, stripped of its generator, is $V_\mu=i\gamma_\mu\cos(k_\mu/2)+\sin(k_\mu/2)$. At zero external momentum the diagonal quadratic contraction on a single axis gives $1/2$: the forward and backward hoppings supply $(1-\gamma_\mu)/4$ and $(1+\gamma_\mu)/4$.

Amputate at nonzero external momentum $p$ before taking $p\to0$. The vertices are bounded, and $\|D_W(0;q)^{-1}\|=F(q)^{-1/2}$. For $|p|<\epsilon$ and $|k|<2\epsilon$ the untraced exchange integrand has norm bounded by $C|k|^{-2}|k+p|^{-1}$, with $C$ fixed in each covariant gauge. Hölder's inequality bounds its integral over this ball by

$$
C\left(\int_{|k|<2\epsilon}|k|^{-3}\,\mathrm d^4k\right)^{2/3}
\left(\int_{|q|<3\epsilon}|q|^{-3}\,\mathrm d^4q\right)^{1/3}
\le C'\epsilon.
$$

The tadpole on the same ball has integral bounded by $C''\epsilon^2$. Off the ball both integrands converge uniformly as $p\to0$. This justifies evaluating the amputated diagrams at $p=0$.

In Feynman gauge the scalar exchange numerator on each axis is

$$
\frac14\operatorname{tr}_{\rm spin}(V_\mu D_W(0;k)^\dagger V_\mu)
=-W(k)\cos k_\mu+\sin^2 k_\mu.
$$

Summing and dividing by $F(k)$ gives $1-4W(k)/F(k)$. Inverting the averaged propagator subtracts the two-linear-vertex exchange from the quadratic hopping contraction. With $C_A=2$ the adjoint quadratic Casimir for fundamental generators $\sigma_i/2$, the one-loop coefficient of the zero-momentum inverse propagator at $m=0$ is

$$
C_A\int_{[-\pi,\pi]^4}\frac{d^4k}{(2\pi)^4}
\frac{2-[1-4W(k)/F(k)]}{\widehat k^2}
=C_A\int_{[-\pi,\pi]^4}\frac{d^4k}{(2\pi)^4}
\left(\frac{1}{\widehat k^2}+\frac{2}{F(k)}\right).
$$

The Majorana Gaussian two-point contraction is the inverse quadratic kernel. There is no closed gluino loop in either connected diagram. The longitudinal part of any covariant-gauge gluon propagator multiplies $\widehat k_\mu\widehat k_\nu$. Since $\sum_{\mu,\,\mathrm{axes}}\widehat k_\mu V_\mu=D_W(0;k)$, its traced exchange numerator is $W(k)$, identical to its quadratic hopping numerator $\widehat k^2/2$. Their difference vanishes pointwise. Solving the mass condition reverses the positive sign of the scalar inverse-propagator shift.

To control the integral, put $u_\mu=1-\cos k_\mu$. Then $F=\widehat k^2+2\sum_{\mu<\nu,\,\mathrm{axis\ pairs}}u_\mu u_\nu\ge\widehat k^2\ge4|k|^2/\pi^2$. The singularity at the origin is integrable in four dimensions. Under the normalized Brillouin integral, the four coordinates are independent, with $\langle\cos k_\mu\rangle=0$ and $\langle\cos^2 k_\mu\rangle=1/2$. Hence $\langle\widehat k^2\rangle=8$ and $\langle F\rangle=8+2\binom42=20$. Strict convexity of the reciprocal yields $\langle1/\widehat k^2+2/F\rangle>1/8+2/20=9/40$.

Taniguchi uses the same action and mass sign. His axial Ward calculation gives $M_R=Z_m^{-1}(M-\Sigma_0)$ with $\Sigma_0<0$. His separate supersymmetry Ward calculation agrees at the reported integration accuracy. Follana and Panagopoulos give the same signed fundamental-representation coefficient. At one loop the fermion representation enters these diagrams only through its quadratic Casimir. [Taniguchi, eqs. (II.1)–(II.2), (IV.16)–(IV.18), (V.13), (V.35)](https://arxiv.org/pdf/hep-lat/9906026) · [Follana and Panagopoulos, eqs. (2)–(8), Table I](https://arxiv.org/pdf/hep-lat/0006001)

The explicit low-band constant $c_d$ of the Wilson bare-coupling window satisfies $0<c_d/2<9/20$. Thus the one-loop mass $g^2[g^2]m_{\rm crit}$ lies strictly below $-c_dg^2/2$ at every $g>0$. To infer the same for an interacting, gauge-invariant tuning along a physical sequence requires existence of that tuning and control of the difference divided by $g^2$. The infinite-volume coefficient does not supply either statement on the finite thermal torus.

The numerical numerator in Taniguchi's equation (IV.17) is $-51.4347$ multiplying $g^2 C_A/(16\pi^2)$. In Follana and Panagopoulos's equation (8), division by $C_F=(N_c^2-1)/(2N_c)$ gives their reported one-loop scalar integral $-2(0.162857058711(2))$ per Casimir. The direct numerical replay integrates one axis exactly using $\int_{-\pi}^{\pi}[A+B(1-\cos k)]^{-1}\,\mathrm dk/(2\pi)=[A(A+2B)]^{-1/2}$ for $A,B>0$, obtained by substituting $\tan(k/2)$. Midpoint cubature in the other three axes gives the following values for $-16\pi^2[g^2]m_{\rm crit}/C_A$.

| Nodes per remaining axis | Midpoint result |
|---:|---:|
| 32 | 51.427318740 |
| 64 | 51.432865801 |
| 128 | 51.434250434 |
| 256 | 51.434596459 |

The strict inequality above follows from the exact integral and Jensen's inequality. These tabulated floats check the normalization of the published numerator. [Exact trace replay and optional cubature](verify_mass.py) · [Explicit nonperturbative choice of $c_d$, §4](../wilson_bare_coupling_window/README.md)

## Periodic scalar comparison at Gaussian order

Use an auxiliary periodic adjoint **scalar** on a periodic $N^4$ lattice and omit the gauge-potential zero mode in its Wilson Gaussian. Fix a constant real color vector $v$ of unit norm in the Pauli metric. For a scalar section $v+g\phi$, the coefficient of $g^2$ of its covariant squared-difference energy per site is

$$
\frac{1}{2N^4}\|\,\mathrm d\phi+[A,v]\,\|^2 .
$$

Here $\mathrm d$ is the ordinary forward lattice gradient, $A$ is the Gaussian link field in anti-Hermitian generator coordinates with the same normalization, and the bracket is taken on each link. The denominator of the Rayleigh quotient has constant term one with this per-site normalization. Minimize this coefficient over mean-zero $\phi$ at fixed $A,v$. Orthogonal projection onto the transverse link space removes the gradient component of $[A,v]$. At each nonzero momentum the projector has trace three and the transverse gauge covariance is that projector divided by $\widehat k^2$. Summing the Pauli color contractions gives $C_A|v|^2$. Thus the expectation of the minimized first-variation coefficient is exactly

$$
\frac{3C_A}{2N^4}\sum_{\substack{k\ne0\\\mathrm{periodic\ lattice\ momenta}}}
\frac1{\widehat k^2}
\ \longrightarrow\
\frac{3C_A}{2}\int_{[-\pi,\pi]^4}\frac{\mathrm d^4k}{(2\pi)^4}\frac1{\widehat k^2}.
$$

The sum on $0<|k|\le\epsilon$ divided by $N^4$ is bounded by $C\epsilon^2$ uniformly in $N$, by $\widehat k^2\ge4|k|^2/\pi^2$ and the $Cj^3$ count of grid points in radius shell $j$. Ordinary Riemann convergence applies outside this ball. Since $u_\mu u_\nu\le u_\mu+u_\nu$ for $0\le u_\mu,u_\nu\le2$, the formula for $F$ gives $F(k)<4\widehat k^2$ almost everywhere. Consequently

$$
-[g^2]m_{\rm crit}-
\frac{3C_A}{2}\int\frac{\mathrm d^4k}{(2\pi)^4\widehat k^2}
=C_A\int\frac{\mathrm d^4k}{(2\pi)^4}
\left(\frac2{F(k)}-\frac1{2\widehat k^2}\right)>0
$$

with the same Brillouin domain in both integrals. This comparison fixes $v$ before averaging. The nonperturbative Wilson form has an antiperiodic spin seam and its sufficient constant $c_d$ comes from the separate rare-block proof.
