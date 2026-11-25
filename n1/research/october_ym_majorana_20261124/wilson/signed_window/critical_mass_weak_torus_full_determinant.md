# The full thermal Ward determinant at every finite rescaled mass and every interior time

Use the two full unsplit [condition-RC spin projections](critical_mass_true_rc_weak_tori.md), at a general observation time $t$; the original prescription uses $t=N/3$. On the unit weak-coupling continuum torus write $\theta=t/N$, $u=1/2-\theta$ and $\sigma=Nm$. In the notation $C_i,S_i,T_i$ of that calculation the continuum determinant satisfies

$$
 \frac{C_1T_2-C_2T_1}{1/2-\theta}>0
       \qquad(0<\theta<1,\ \sigma\in\mathbb R),                       \tag{1}
$$

with strictly positive continuous extension at $\theta=1/2$. In particular it has a simple time zero at the midpoint for every real rescaled mass. Fix $M>0$ and $0<\eta<1/2$. On sufficiently weak thermal tori there is one sequence of thresholds $g_N^*\downarrow0$ such that at every $0<g_N\le g_N^*$, simultaneously on all $|Nm|\le M$ and all $\eta N\le t\le(1-\eta)N$ with $2t\ne N$, the actual oriented determinant has the sign of $N/2-t$ and the original ratio obeys

$$
 \sup_{t,\,|\sigma|\le M}
 \bigl(|N\mathfrak m_{N,t}(\sigma/N)-\sigma|
         +|\partial_m\mathfrak m_{N,t}(\sigma/N)-1|\bigr)\longrightarrow0 .
                                                                         \tag{2}
$$

There is exactly one simple real zero on this interval at each such time. This includes the closest integer times on either side of the antipode. At an exact even-period antipode both original determinants vanish by temporal reflection. The thresholds here are from fixed-torus weak coupling.

**Full massive continuum spin columns.** Use common color and clover units as in [the zero-mass evaluation](critical_mass_weak_torus_explicit_coefficient.md). For a nonzero photon spatial momentum $q=2\pi k$ with $k\in\mathbb Z^3$, set $r=|q|$, $E=(r^2+\sigma^2)^{1/2}$, and take the orthonormal direction $3$ along $q$. The bosonic scalar factor is $B=\cosh(ru)/(2r\sinh(r/2))$ and the scalar thermal gluino factor is $F=\sinh(Eu)/(2E\cosh(E/2))$. Its full opposite-momentum Dirac propagator is $-\gamma_0 F'+ir\gamma_3 F+\sigma F$, where a prime denotes $\partial_\theta$. For each transverse polarization the traced scalar projection permits only the term $\sigma F$ and contracts it against the diagonal electric and magnetic covariances $-B''$ and $r^2B$ with equal signs. Their sum vanishes at separated times. The temporal spin projection retains only the original vector numerator, and the two transverse polarizations together give $-4r^2(BF)'$. Hence

$$
 C_{1,k}=0,\qquad
 C_{2,k}=\frac{r}{2\sinh(r/2)\cosh(E/2)}
       \left[(1+r/E)\cosh((E+r)u)+(1-r/E)\cosh((E-r)u)\right]
               \quad (k\ne0).                                        \tag{3}
$$

The longitudinal electric covariance at nonzero $k$ contributes only a time contact. At $k=0$ the three separated electric covariances are $-2/3$ and the three magnetic covariances $1/3$. The spin-scalar numerator of the spatially constant gluino is $\sinh(\sigma u)/(2\cosh(\sigma/2))$ and its temporal vector numerator is $\cosh(\sigma u)/(2\cosh(\sigma/2))$, including at zero mass by continuity. The scalar trace adds the electric and magnetic covariances; the temporal trace reverses the electric signs. Thus

$$
 C_{1,0}=-\frac{\sinh(\sigma u)}{2\cosh(\sigma/2)},\qquad
 C_{2,0}=\frac{3\cosh(\sigma u)}{2\cosh(\sigma/2)} .                 \tag{4}
$$

Summing (3) and (4) gives both full $C_i$. On compact interior time intervals the series and every fixed time derivative, also after one mass derivative on compact mass sets, converge absolutely by their exponential tail.

**Sign including the divided midpoint value.** At separated points the exact continuum Ward and blade identities give $S_i=-\sigma C_i$, $2T_1=C_2'+\sigma C_1$, $2T_2=C_1'+\sigma C_2$. Therefore

$$
 C_1T_2-C_2T_1=-\tfrac14\partial_\theta(C_2^2-C_1^2)
                  =\partial_u(H_+H_-),\qquad H_\pm=(C_2\pm C_1)/2 .
$$

Equations (3)–(4) express $H_+(u)$ as the Laplace transform of a positive measure on real frequencies, and $H_-(u)=H_+(-u)$. Indeed the two coefficients in (3) are nonnegative, and $3\cosh(\sigma u)\mp\sinh(\sigma u)$ has positive coefficients at both exponential frequencies. The measure has two distinct frequencies because (3) includes $\pm(E+r)$ with strictly positive coefficients for every $k\ne0$. Its convolution with its reflected measure is positive, symmetric, and has weight at nonzero frequency. Thus $H_+H_-$ is a positive sum of hyperbolic cosines. Its $u$ derivative has the sign of $u$, and its second derivative at zero is strictly positive. This proves (1), uniformly separated from zero after division on the indicated compact mass and time intervals.

**Nearest integer times.** The free weak-torus limits of the scaled six columns in [the joint column theorem](critical_mass_true_rc_weak_tori.md) hold on this full compact set, with a continuous time interpolation and one $\theta$ derivative, also after one $\sigma$ derivative. For nonzero spatial modes use the same temporal image formulas at real index $N\theta$ outside the contact neighborhood, keeping the fixed offsets of the actual lattice differences. A $\theta$ derivative costs at most $C(1+|k|)$ from the exponent $N E_{B,F}$; mixed differentiation of an image gives a further fixed polynomial dominated by the same exponential with a smaller rate. For $k=0$ the antiperiodic powers of $1+\sigma/N$ extend at real exponents and converge with these derivatives, including at zero mass. The contact part vanishes throughout this interior interval. These interpolations agree with the original discrete weak contractions at all sampled central times.

The [exact temporal site reflection](thermal_antipode_ward_rank.md) carries the full mass row and the centrally differentiated temporal current rows to spinors. It gives odd scalar projections and even temporal projections about $\theta=1/2$ for all three columns. Thus both determinants are odd on the actual integer times. Replace each interpolated weak determinant by its odd part, which preserves these samples and their $\sigma$ derivatives. For any smooth odd function of $u$, its quotient by $u$ is the integral of its $u$ derivative from $0$ to $u$ in scaled coordinates. Consequently the weak numerator and denominator, multiplied by $N^{10}$ and $N^9$ respectively and divided by $u$, converge uniformly in $C^1$ with respect to $\sigma$ on all sampled $u\ne0$. Their continuum limits are respectively $\sigma$ times (1) and (1), in the same full source normalization. The denominator limit is strictly positive. Finite-$N$ weak convergence of the actual oriented columns and their first mass derivatives permits a common threshold with errors $O(N^{-3})$ after the individual physical rescalings, simultaneously on the finite set of sample times and compact $\sigma$ interval. For every sample other than the exact midpoint, $|u|\ge1/(2N)$, so these errors still vanish upon division by $u$. Restoring the same $g^2$ per pair preserves the determinant sign. Ratio differentiation gives (2); opposite endpoint signs and its positive derivative give the simple zero. At the exact midpoint the original signed identities apply directly.
