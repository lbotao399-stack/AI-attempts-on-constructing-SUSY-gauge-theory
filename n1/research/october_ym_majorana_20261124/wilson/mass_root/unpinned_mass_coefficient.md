# Signed leading coefficient of the unpinned short-path mass on the thermal three-site torus

For the [original unpinned two-field mass condition](unpinned_local_mass.md) on the thermal $3^4$ Wilson lattice, the unique real zero at large inverse coupling satisfies
$$
 \boxed{\lim_{g\downarrow0}\frac{m_*(g)}{g^2}
 =-\frac{26818368031416097}{134318082943088352}.}              \tag{1}
$$
This is an actual fixed-volume limit of a signed physical source ratio. Its negative sign makes the zero strictly negative for every sufficiently small positive $g$. The on-shell Ward counterterm is defined by a different projection and limiting procedure.

## Only two curvature insertions survive

Use $A,H,B$ from the local mass calculation, put $C_F=B+A^2$ (this symbol denotes the Clifford curvature, not the fixed Majorana charge matrix), and denote the gauge-covariant spin-scalar operator $(m+H)^2+B$ by $K$. Then
$$
 D_W D_W^\dagger=K+[A,H]-C_F .
$$
Both $[A,H]$ and $C_F$ have operator norm at most $C_V\sqrt{S_W}$, by their elementary oriented plaquette commutators. In a fixed neighborhood of all central flat holonomies in the tree section, $K$ and $D_W$ are invertible uniformly near $m=0$ because the free thermal symbol has a strictly positive singular gap on this fixed torus. The term $(m+H-A)K^{-1}$ in $D_W^{-1}$ has only scalar and vector spin components and gives zero after trace against $C_F$. In the next term of the resolvent expansion the leading scalar trace at $m=0$ is
$$
 \operatorname{Tr}\big[C_F(H_{\rm free}-A_{\rm free})K_{\rm free}^{-1}
                   (C_F-[A,H])K_{\rm free}^{-1}\big].           \tag{2}
$$
Replacing the intermediate coefficients and $P_0$ by their central free values costs $o(g^2)$ after normalized pure-gauge integration: these coefficients are continuous near the central representatives; the bracketed two defects cost $C_V S_W$. The relative $S_W/g^2$ moment outside any such neighborhood tends to zero by the half-exponent and the center law. There the original polynomial trace is bounded pointwise by $C_V S_W$ as proved without using an inverse in the unpinned theorem. The next resolvent term costs $C_V S_W^{3/2}$, with expectation at most $C'_V g^3$. These arguments justify (2) in the true signed integral even at occasional singular configurations.

Use normalized Fourier modes for the gauge curvature at plaquette centers. The free fermion momentum $k$ is periodic in the three spatial directions and half-shifted in time; the gauge momentum $q$ is periodic in every direction. Write $s_\mu=\sin(k_\mu+q_\mu/2)$, $c_\mu=\cos(k_\mu+q_\mu/2)$ and $b_\mu=\sin(k_\mu+q_\mu)$. For a plane $p=(\mu,\nu)$, $\mu<\nu$, the matrices of $C_F/g$ and $[A,H]/g$ from $k$ to $k+q$, per curvature Fourier amplitude, are respectively
$$
 U_p=\gamma_\mu\gamma_\nu c_\mu c_\nu,\qquad
 E_p=i(\gamma_\nu c_\nu s_\mu-\gamma_\mu c_\mu s_\nu),
 \tag{3}
$$
times the adjoint color generator and $1/\sqrt V$. For example each signed two-hop commutator of orientations $u,v\in\{\pm1\}$ gives the signed curvature $uv$ at plane center $x+(u\hat\mu+v\hat\nu)/2$ followed by its two free shifts. The additional factors of $uv$ in $[\nabla_\mu,\nabla_\nu]$ make both signed averages cosines. In $[A,H]$ the symmetrized shift in one direction replaces its cosine with $i$ times sine, with the displayed relative minus sign. The remainders from nearby background rotations multiplying the curvature converge to zero in the normalized second moments. The reverse matrix elements of $C_F$ use the same midpoint $k+q/2$.

## Exact finite thermal sum

Write $W(k)=\sum_\mu(1-\cos k_\mu)$ and $D(k)=W(k)^2+\sum_\mu\sin^2k_\mu$. By [the toron covariance theorem](thermal_curvature_covariance.md), for $q\ne0$ the color-diagonal curvature covariance on the plane labels is the projector
$$
 \Pi_{\mu\nu,\rho\sigma}(q)=
 \frac{\widehat q_\mu\widehat q_\rho\delta_{\nu\sigma}
       -\widehat q_\mu\widehat q_\sigma\delta_{\nu\rho}
       -\widehat q_\nu\widehat q_\rho\delta_{\mu\sigma}
       +\widehat q_\nu\widehat q_\sigma\delta_{\mu\rho}}
      {\sum_\alpha \widehat q_\alpha^2},\qquad
 \widehat q_\mu=2\sin(q_\mu/2).
$$
At $q=0$ one must use $\Pi(0)=I_6/3$. The two generators in (2) give color trace $-2$ per adjoint direction, hence $-6$ in total. The free denominator in the mass ratio has spin/color trace $12\sum_k\sum_\mu\sin^2 k_\mu/D(k)$ after cancelling $P_0(I)$. At the simple root the slope tends to one, giving the additional minus sign $m_*(g)/g^2=-M_g(0)/g^2+o(1)$. Thus set
$$
 t_{p p'}(k,q)=\frac14\operatorname{tr}_4[
 U_p (W(k+q)-i\sum_\alpha\gamma_\alpha b_\alpha)(U_{p'}-E_{p'})].
$$
The limiting ratio is
$$
 \frac{2}{V}
 \frac{\displaystyle\sum_{k,q\ {\rm thermal/gauge\ modes}}
                 \sum_{p,p'\ {\rm planes}}\Pi_{pp'}(q)
             \frac{t_{pp'}(k,q)}{D(k)D(k+q)}}
      {\displaystyle\sum_{k\ {\rm thermal\ modes}}
                     \frac{\sum_\mu\sin^2 k_\mu}{D(k)}} .       \tag{4}
$$
In particular with $p'=(\rho,\sigma)$ the trace is explicitly
$$
 t_{pp'}=c_\mu c_\nu\big[-W(k+q)c_\rho c_\sigma\delta_{pp'}
   +c_\rho s_\sigma(b_\nu\delta_{\mu\rho}-b_\mu\delta_{\nu\rho})
   -c_\sigma s_\rho(b_\nu\delta_{\mu\sigma}-b_\mu\delta_{\nu\sigma})\big].
$$

On the three-site torus every cosine in (4) is a half-integer and every sine is a half-integer times $\sqrt3$. The [rational finite replay](verify_unpinned_mass_coefficient.py) evaluates all 81 thermal momenta with all 81 gauge momenta and every curvature plane pair. The denominator in (4) is $1594005804/136929793$. The separate contributions to (4) are
$$
 -\frac{9508923146618939}{48503752173893016}\quad(q\ne0),
 \qquad -\frac{574322830011587}{158739552569104416}\quad(q=0).
$$
Their sum is (1). Dropping the six angular Gaussian modes of the noncommuting torons changes the result. Formula (4) applies to any fixed equal-period torus of extent at least three with its own momenta. It imposes no bound uniform under growing volume.
