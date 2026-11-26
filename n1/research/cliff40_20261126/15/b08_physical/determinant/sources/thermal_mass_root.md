# Two inequivalent mass conditions in the finite thermal Wilson integral

Fix a common period $N\ge3$, temporal separation $1\le s<N/2$, and the ordinary periodic $SU(2)$ gauge torus with $V=N^4$ sites. The single adjoint Majorana fermion is antiperiodic in time and periodic in space. Write $D_W(m)$ for the Wilson matrix with Wilson parameter one and dimensionless bare mass $m$, $C$ for charge conjugation, and $P_m=\operatorname{Pf}(CD_W(m))/\operatorname{Pf}(C)$ for the oriented vacuum weight. The links have product Haar probability $dU$. The exponent is $-S_W/g^2$ with $S_W=4\sum_{\mathrm{plaquettes}}(1-\operatorname{tr}_{\mathbf 2}U_p/2)$; each elementary square occurs once. [Wilson conventions, Eqs. (1)–(2)](../stage30_20261124/wilson/axial_mass/thermal_mass_endpoint.md)

**Theorem.** Each of the following scalar two-gluino conditions in the full compact integral has a unique simple zero in a fixed neighborhood of $m=0$ at every sufficiently small $g>0$. Write $m_N(g)$ for the zero of the color trace and $m_N^{\rm hol}(g)$ for the zero of the spatial-holonomy projection, with $s$ fixed. Both are real analytic for $g>0$ in that interval. They satisfy
$$
-\infty<\lim_{g\downarrow0}m_N(g)\log(1/g)<0,\qquad
\lim_{g\downarrow0}\frac{m_N^{\rm hol}(g)}{g^2}\in\mathbb R .
$$
The two mass values are distinct for all sufficiently small $g>0$. Equations (4) and (6) give the coefficients. All estimates below are at fixed $N$. The second coefficient can vanish.

## 1. The two insertions

Choose a root on every spatial slice, and on a cut spatial cube choose paths from each site to the root. Translate the same paths at each time. Let $B_t$ be the row transporting each color spinor to that root by the adjoint path at time $t$ and adding the results with coefficient $N^{-3/2}$. Take the Grassmann ordering $\lambda(0)\bar\lambda(s)$ with $\bar\lambda=\lambda^TC$. On nonsingular fields let $J_m$ be $P_m$ times the real spin-color trace of $B_0D_W(m)^{-1}B_s^\dagger$ closed by the inverse root transporter and divided by twelve. The forward temporal path from $0$ to $s$ avoids the seam. Both paths together make the trace gauge invariant.

For the second insertion take one directed spatial period in direction 1 based at each root, with fundamental holonomy $\Omega_1$. Set $h=(\Omega_1-\Omega_1^{-1})/2$ in Pauli coordinates, with real inner product $-\operatorname{tr}(hh')/2$ and $|h|^2=1-(\operatorname{tr}\Omega_1/2)^2$. For a transported gluino matrix $\lambda$ in the Wilson generators $T_i=-i\sigma_i/2$, where $\sigma_i$ are the Pauli matrices, the color row of $h$ acts by $-\operatorname{tr}_{\mathbf2}(h\lambda)$. Its three entries are the coordinates of $h$ in $-i\sigma_i$; the gluino components retain their Wilson normalization. At both endpoints contract $B_t$ with the color row $|h_t|^2h_t$. Let $j_m$ be $P_m$ times the real spin trace of the resulting two-row covariance divided by four. Each odd field is gauge invariant and changes sign under the center transformation crossing its spatial cycle. The product is center invariant. Its spatial support includes that cycle.

For both observables use the full oriented complementary Pfaffian minors wherever the inverse has a kernel. This follows by differentiating the finite Grassmann Gaussian with two independent sources and multiplying the second spin index by $C$. On invertible fields $(CD_W)^{-1}C=D_W^{-1}$; the minor identity extends polynomially in $m$ through every zero. The numerators and their mass derivatives are smooth in the compact links. Each condition sets the gauge integral of its numerator to zero. The vacuum integral is positive in the neighborhood used below. For the distinction between a phase prescription and an insertion through a kernel see [Craig](https://arxiv.org/abs/2610.09093) and [Witten, §2.3](https://arxiv.org/html/2611.05051v1#S2.SS3). Here the regulator and the complementary minors are finite Wilson matrices.

At a central flat orbit all adjoint parallel transports can be set to the identity. The rows select zero spatial momentum. The forward time shift $T$ has $T^N=-1$. Multiplying $1+m-T$ by its finite geometric sum and doing the same for $T^{-1}$ gives the two spin-projector contributions at kernel entry $(0,s)$. The forward power $s$ has positive sign and the return power $N-s$ has negative sign. Each spin projector has rank two. Hence
$$
f_s(m)=\frac{J_m(1)}{P_m(1)}
=\frac{(1+m)^{N-s-1}-(1+m)^{s-1}}{2[(1+m)^N+1]},
\qquad f_s(0)=0,\qquad f_s'(0)=\frac{N-2s}{4}. \tag{1}
$$

## 2. Pure Wilson normalization and the regular flat integral

Divide by rooted site gauge transformations. Near each central orbit use the four constant Pauli rows $A$ and the $d=9(V-1)$ mean-zero transverse coordinates $Y$ in $U_\mu(x)=\exp(A_\mu+Y_\mu(x))$. Let $r$ be the largest row length and $z$ the six perpendicular components of the other three rows relative to that row. At constant links the first derivative in $Y$ vanishes by translation invariance. At zero the transverse Hessian is the scalar nearest-neighbor Laplacian on nine transverse color components at every nonzero momentum. Its gap persists in a small chart at fixed $N$. For two rows with mutual angle $\phi$, the plaquette deficit is $2\sin^2(|A_\mu|/2)\sin^2(|A_\nu|/2)\sin^2\phi$. The three pairs with a longest row give the lower bound, and expanding each cross product around the common row gives the upper bound. Consequently
$$
 c_N(r^2|z|^2+\|Y\|^2)\le S_W\le C_N(r^2|z|^2+\|Y\|^2).
$$
After integrating the axis and bounding the three longitudinal intervals, the density is bounded by $C_N r^5dr\,d^6z\,d^dY$, with $|z|\le\sqrt3r$. The smooth rooted Jacobian at zero is $(16\pi^2)^{-3V-1}V^{9/2}\prod_{k\ne0}s(k)^{3/2}$. Here and below products over $k$ range over the $V$ momenta $2\pi j/N$, and $s(k)=\sum_{\mu\,\mathrm{axes}}(2-2\cos k_\mu)$. The rooted scalar gradient cofactor is $V^{-1}\prod_{k\ne0}s(k)$ in each of three colors. The twelve constant columns have length $\sqrt V$. [Rooted chart and Jacobian, §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e369aa13006958f7e156467b556666ae04b7051a/n1/weak_coupling_measure.md)

Away from the sixteen center-valued angle tuples, the rooted flat locus has dimension six (four angles and the common axis). On each nontrivial adjoint Fourier character the linearized curvature is exterior multiplication by the vector of shift eigenvalues minus one. Contraction with its metric dual divided by its squared length contracts that complex. The neutral trivial character contributes four deformations, and two constant conjugations survive the rooted quotient. This leaves $d+6$ positive normal Hessian eigenvalues. Write $U_\alpha$ for the flat representative $\exp(\alpha_\mu T_3/N)$ with $T_3=-i\sigma_3/2$ and $\alpha\in[0,4\pi)^4$. Define the regular angular weight
$$
 h_N(\alpha)=
 \prod_{k\ne0}s(k)^{-1}
 \prod_k [s(k+\alpha/N)s(k-\alpha/N)]^{-1}.
$$
Indeed the ratio of orbit Gram factor to transverse Hessian factor on each nonzero covariant mode is $\sqrt{s/s^3}=s^{-1}$. The angle measure, with the Weyl identification included, has common Gaussian prefactor
$$
 C_{\rm reg}=(2\pi)^{(d+6)/2}(16\pi^2)^{-3V}\sqrt V/(8\pi).
$$
This uses the orbit stabilizer length $4\pi\sqrt V$, four angle columns of length $\sqrt V/N$, and fundamental Haar probability. [Orbit volume calculation, §2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e369aa13006958f7e156467b556666ae04b7051a/n1/flat_mass_correlation.md)

For a smooth gauge-invariant amplitude $F$ vanishing at the centers, $|F|\le C_N(r+\|Y\|)$. In $r<\sqrt g$ its integral is bounded by $C_Ng^{d+6}\sqrt g$; for $\sqrt g\le r<\delta$ the Gaussian widths of $z,Y$ are $g/r,g$, and the integral is bounded by $C_Ng^{d+6}\delta$ for $\delta\le1$. On regular compact subsets normal dilation by $g$ gives the Gaussian integral, and the complement of flat neighborhoods has strictly positive action minimum. Therefore
$$
 \lim_{g\downarrow0}\frac{\int F e^{-S_W/g^2}dU}{C_{\rm reg}g^{d+6}}
 =\int_{[0,4\pi)^4}h_N(\alpha)F(U_\alpha)\,d^4\alpha . \tag{2}
$$
The same bound applies to every bounded smooth family with uniform chart derivatives. For a center-invariant $F$ with a common nonzero central value subtract that value first.

In the pure integral $F=1$ the annulus $\sqrt g<r<\delta$ supplies a logarithm. Resolve the three other rows into longitudinal components $r u_i$ and perpendicular components $(g/r)v_i$; put $Y=g y$ and $r=g^\lambda$. For $0<\lambda<1/2$ the Jacobian after radial rescaling gives $g^{d+6}\log(1/g)d\lambda$. At any fixed interior $\lambda$, the perpendicular Gaussian has matrix $V[(1+|u|^2)I-uu^T]$ in each of two colors. This follows from the exact commutator formula: the perpendicular cross products of two small perpendicular rows, divided by $g$, vanish as $g/r^2\to0$. Translation invariance removes the linear transverse term. The nonconstant Gaussian integral is $(2\pi)^{d/2}\prod_{k\ne0}s(k)^{-9/2}$. The perpendicular determinant gives $(2\pi/V)^3/(1+|u|^2)^2$. Radial projection of one of the eight faces of the four-cube onto the unit three-sphere gives $\int_{[-1,1]^3}(1+|u|^2)^{-2}d^3u=2\pi^2/8$. Include four choices of longest row, axis area $4\pi$, and log width $1/2$. The constant-row residue per center is $16\pi^6/V^3$. The chart bound gives an integrable Gaussian for the rescaled variables, bounded uniformly in $\lambda$; the domain boundary in $u$ has zero measure. The core $r<\sqrt g$ contributes at most $C_Ng^{d+6}$. Multiplying by the rooted Jacobian, the nonconstant Gaussian and sixteen centers yields
$$
 \lim_{g\downarrow0}\frac{\int e^{-S_W/g^2}dU}{C_{\rm reg}g^{d+6}\log(1/g)}
 =16\pi^2 V\prod_{k\ne0}s(k)^{-3}. \tag{3}
$$

## 3. Sign of the color trace

On a flat background move the four commuting holonomies to the seams. The spatial rows at $0,s$ are translates and the temporal path stays inside the cut interval. The squared Fourier coefficients of the equal spatial rows are nonnegative in each of the three color characters. For any allowed spatial momentum $k$ put $b=1+\sum_{i\,\mathrm{spatial\ axes}}(1-\cos k_i)$ and $S^2=\sum_{i\,\mathrm{spatial\ axes}}\sin^2 k_i$. At $m=0$ the spin-scalar symbol at temporal momentum $q$ is
$$
 \frac{b-\cos q}{b^2+1+S^2-2b\cos q}
 =\frac1{2b}+\frac{b^2-1-S^2}{2b(b^2+1+S^2-2b\cos q)},\qquad
 b^2-1-S^2=(b-1)^2+\sum_{i\,\mathrm{spatial\ axes}}(1-\cos k_i)^2.
$$
The first term drops at distinct times. At nonzero spatial momentum the second coefficient is positive. Let $0<u<1$ satisfy $b(u+u^{-1})=b^2+1+S^2$. The infinite-line inverse of the remaining scalar denominator at separation $s$ is $u^{|s|}/[b(u^{-1}-u)]$ by the second-order difference equation at and away from zero. For temporal twist $e^{i\theta}$ including the spin seam, sum its images by two geometric series. After removing the positive infinite-line prefactor the real numerator and denominator are
$$
 u^s-u^{2N-s}+(u^{N-s}-u^{N+s})\cos\theta,
 \qquad 1-2u^N\cos\theta+u^{2N}.
$$
The numerator is at least $(u^s-u^{N-s})(1+u^N)>0$. The neutral spatial zero mode contributes zero by (1). On the open dense set with a noncentral spatial holonomy, every charged spatial momentum is nonzero and each charged row has nonzero norm. The Wilson matrix there is invertible at $m=0$: a kernel spinor must saturate all covariant difference squares in $\operatorname{Re}D_W(0)$, while the charged spatial phase and neutral thermal phase exclude a parallel spinor. Continuation from $m>0$ gives $P_0>0$. Thus $J_0>0$ on that set and $J_0\ge0$ on all flats by continuity.

In a neighborhood of zero $P_m(1)>0$, since all central thermal momenta are nonsingular at zero. Apply (2) and (3) to $J_m,P_m$ and their mass derivatives after subtracting their central values. The normalized correlator tends in $C^1$ to (1). Its slope is positive on a sufficiently small interval around zero; its endpoint signs persist and its unique zero tends to zero. At $m=0$ the numerator obeys (2) directly. The mean-value theorem and (1)–(3) give
$$
 \lim_{g\downarrow0}m_N(g)\log(1/g)=
 -\frac{4\int_{[0,4\pi)^4}h_N(\alpha)J_0(U_\alpha)\,d^4\alpha}
 {(N-2s)P_0(1)\,16\pi^2 V\prod_{k\ne0}s(k)^{-3}}<0. \tag{4}
$$

## 4. The projected condition through the singular flat orbits

On a flat with $h\ne0$ the color line along $h$ is parallel on the whole torus. Its Wilson matrix is the free neutral matrix. Both slice rows have constant neutral spatial wavefunction, with their winding axes related by temporal parallel transport. Consequently
$$
 j_m(U_\alpha)=P_m(U_\alpha)|h|^6 f_s(m). \tag{5}
$$
The same identity holds when $h=0$ since both rows vanish. In fact $j_0$ vanishes on all configurations of links in a common Cartan, including nonconstant ones. In that gauge each path preserves the neutral component, each slice has one constant color row, and the neutral free matrix element is zero. The polynomial minor identity extends through charged kernels, by evaluating at nonsingular masses and continuing in $m$. The neutral row lengths may differ between slices.

At a common-Cartan configuration the gauge stabilizer contains the constant Cartan circle. The differential of the scalar $j_0$ is invariant under this circle. On every charged link tangent plane the circle average is zero, hence its differential is zero there; on neutral tangents it differentiates the preceding identically zero restriction. At a gauge transform of such a configuration use covariance. This proves $j_0=d_Uj_0=0$ at every flat, including the commuting projection $Y=z=0$ in a central chart.

At a center $h=0$ on each row. Smoothness of the minors and the product of two cubic row factors give $|j_m|+|\partial_m j_m|\le C_N(r+\|Y\|)^6$ uniformly for $m$ in a fixed compact interval. Two link-coordinate derivatives lower this vanishing order by at most two. Taylor expansion along the straight segment from the commuting projection to $(A,Y)$ therefore gives
$$
 |j_0(A,Y)|\le C_N(r+\|Y\|)^4(|z|+\|Y\|)^2 .
$$
For $r<\sqrt g$ the integral of the degree-six bound is at most $C_Ng^{d+9}$. For $\sqrt g\le r<\delta\le1$ rescale $Y$ and $z$ with their two Gaussian widths as in §2. In every Gaussian moment $r+\|Y\|$ costs at most a constant times $r$, and $|z|+\|Y\|$ costs at most a constant times $g/r$. Thus
$$
 \int_{\sqrt g\le r<\delta}|j_0|e^{-S_W/g^2}dU
 \le C_N g^{d+8}\int_0^\delta r\,dr .
$$
For $\partial_m j_m$ the degree-six bound on the same interval gives $C_Ng^{d+6}\int_0^\delta r^5dr$. These estimates are uniform in the central neighborhoods at this period.

On a regular flat let $H$ be the normal Hessian of $S_W$ in the product Pauli metric, and let $D_\perp^2 j_0$ be the second derivative on this normal space; one can quotient gauge directions orthogonally. Since $j_0=dj_0=0$, normal dilation and Gaussian integration give $\tfrac12\operatorname{Tr}(H^{-1}D_\perp^2j_0)$ at the next order, without derivatives of the action or density. Pointwise domination on compact regular patches follows by Taylor's formula and the positive normal quadratic bound. For the absolute integral of the normal quadratic form near any omitted center, apply the same normal limit to $|j_0|$ on compact truncated annuli and the preceding bound, then exhaust the punctured neighborhood. Thus the coefficient extends as an absolutely integrable function of the four angles. The positive slope follows from (1), (2), and (5) since $P_0|h|^6>0$ on an open set. The $g^{-(d+6)}$-scaled unnormalized integral converges locally in $C^1$ to $C_{\rm reg} f_s(m)\int h_N P_m|h|^6d^4\alpha$. Its simple zero persists by endpoint signs and monotonicity. The mean-value theorem now gives
$$
 \lim_{g\downarrow0}\frac{m_N^{\rm hol}(g)}{g^2}
 =-\frac{\int_{[0,4\pi)^4}h_N(\alpha)\operatorname{Tr}(H^{-1}D_\perp^2j_0)(U_\alpha)\,d^4\alpha}
 {2 f_s'(0)\int_{[0,4\pi)^4}h_N(\alpha)P_0(U_\alpha)|h|^6\,d^4\alpha}. \tag{6}
$$
At every $g>0$ both finite integrals are real analytic in $(m,g)$ by compactness; both roots have nonzero mass slope on their positive weak-coupling intervals. Equation (4), equation (6), and $g^2\log(1/g)\to0$ prove the asserted separation.

The sign of (6), bounds uniform in $N$, and identification of either zero with a renormalized local supercurrent Ward mass remain open. In particular (4) takes $g\downarrow0$ before changing $N$; inserting $g^2=K/\log N$ into that limit would require a new bound. [Interacting mass trajectory, issue #15](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/15)

Writing $b_{N,s}$ for the right hand side of (6), the central spin trace and fourth-order Gaussian remainder give the stronger bound
$$
 |m_N^{\rm hol}(g)-b_{N,s}g^2|\le C_N g^4\log(1/g).
$$
The calculation uses the vanishing first link derivative of the open-color separated spin trace at the central field. Its two cubic rows then give order eight; the fourth normal remainder in the central annulus integrates as $g^{d+10}\int_{\sqrt g}^{\delta}dr/r$. [Detailed derivative and remainder calculation](holonomy_review.md#central-spin-trace-and-a-remainder-bound-for-the-polynomial-insertion)

For the strictly local odd insertion formed from one elementary magnetic plaquette and the gluino at its base, the scalar correlator divided by $g^2$ has a strictly positive limit at $m=0$. There is an interval about zero containing no mass zero of that test at small $g>0$. [Local two-gluino coefficient and proof](local_plaquette.md)

For temporal separations $s/N\to\tau\in(0,1/2)$, the same local test has a simple root in a shrinking negative-mass interval. Its ordered limit $\lim_{N\to\infty}N^4\lim_{g\downarrow0} m_{p,N}(g)=-D_\tau/A_\tau$ is strictly negative, with both constants given by absolutely convergent thermal momentum sums. [Ordered local calculation, Eq. (8)](local_plaquette.md#growing-separation-after-the-weak-coupling-limit)
