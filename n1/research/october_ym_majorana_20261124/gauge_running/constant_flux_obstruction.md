# Constant curvature obstructs closure in the fixed next gauge reference on the GOOD tube

Use the actual normalized first Wilson–Majorana block, zero original and retained spinors, and $|m|\le1/2592$. Take a fixed sufficiently large coarse cubic period $N$ divisible by three, and fine period $3N$. Keep the ordinary thermal fermion seam. Write $F$ for a single real Pauli curvature angle on the coarse $12$ planes with Abelian plaquette $\exp(i F\sigma_3/2)$. Put $\theta=4\pi/N^2$ and use the four quantized fluxes $F=n\theta$, $0\le n\le3$. Every density in the comparison lives on this same finite torus.

## Exact stationary fields in the first physical fiber

On fine directions $1,2$ put $f=F/9$, use integer coordinates $0\le x_1,x_2<3N$, and take
$$
 U_{0,1}(x)=e^{-if x_2\sigma_3/2},\qquad
 U_{0,2}(x)=
 \begin{cases}
 e^{if(3N)x_1\sigma_3/2},& x_2=3N-1,\\
 I,&x_2<3N-1.
 \end{cases}
$$
The two other links are identity. Adjacent plaquettes in the $12$ plane have the same angle $f$ even at the double seam, since $f(3N)^2=4\pi n$. The other plaquettes are identity. For the ordered root connector, translated triple and reverse connector of the physical kernel let $P_0$ be the straight triple and $r$ the common offset from $\{0,1,2\}^4$. Abelian Stokes on the strip gives the exact ratio $P_r P_0^{-1}=\exp[(3i/2)\sum_{\nu\ne\mu} r_\nu f_{\nu\mu}\sigma_3]$ in direction $\mu$, with $f_{12}=f=-f_{21}$ and the other entries zero. This remains valid across the periodic seam because the strip lifts and each elementary plaquette is as above. The average of the three phases along one offset axis is
$$
 \frac{1+e^{it\sigma_3}+e^{2it\sigma_3}}3
   = e^{it\sigma_3}(1+2\cos t)/3,\qquad t=3 f_{\nu\mu}/2 .
$$
The real factor is positive for these small fluxes. Consequently the polar link $U_{1,e}=M_e/\sqrt{\det M_e}$ equals the straight triple times a Cartan phase depending only on direction. Around a coarse square these four added phases cancel. The remaining thin square encloses nine fine plaquettes, proving that every coarse $12$ plaquette has angle $F$.

At this pair of fields each first tree transition $4(a_e-q_e)$ is zero. The function $a_e-q_e$ is smooth and nonnegative near the pair ($a_e>0$), so its first differential vanishes in every fine direction. The Wilson first variation vanishes as well: at any varied link the two plaquettes of each incident orientation have the same angle, giving opposite diagonal color contributions, and the trace with either off-diagonal Pauli generator vanishes. All transports around the varied link commute with $\sigma_3$. These facts check stationarity also for variations outside the Cartan algebra.

In the original one-cell forest gauge each internal nonforest link is the holonomy of a loop of bounded size, while each crossing link divided by its straight triple, in the same endpoint frames, is also a loop of bounded size. Indeed connect its two endpoints to the corresponding block roots by their original forest paths and close the resulting word by the straight triple. These loops lift to closed loops on the grid and are filled by a bounded number of fine faces, uniformly even for blocks meeting the seam. Their chords are bounded by $C|f|$. Replacing the straight triple by its polar coarse link costs at most $C|f|$ by the offset identity. Thus the forest-fixed fine field differs from $E(U_1)$ by at most $C|F|$ in the multiplicative Pauli supremum norm. Choose $N$ once large enough to fit the fixed inner stationary ball. The [center contraction](../compact_whitening/center.md) for the classical action from [the saddle estimate, (5)–(6)](../stationary_response/one_loop_response.md) has a unique stationary point in that ball. The constructed field is precisely this center. The integrated saddle theorem includes all other compact fine histories.

All tree transitions vanish at this center, and there are 81 fine $12$ plaquettes per coarse site. Consequently, writing $V_1=N^4$ and $\rho_{\rm out}$ for the actual first output at zero spinors, there is a field-independent $k(g)$ such that on these four backgrounds
$$
 -V_1^{-1}\log\rho_{\rm out}(U_1,0,0)
   = k(g)+g^{-2}324[1-\cos(F/18)]+e_g(F),\qquad
 |e_g(F)|\le C .
 \tag{1}
$$
The fixed-exponent one-loop terms have bounded size per site and the integrated error is bounded by $Cg(1+\log(1/g))^d$. Equation (1) is a finite-torus identity with a bounded asymptotic error. The [exact replay](verify_constant_flux.py) tests the ordered paths at the ordinary and seam corners and the three-row cancellation below.

## Every canonical curvature and vacuum row

For the [canonical compact Wilson reference, (4), (8)](../../stage35_followup_20261124/compact/loop_reference_realization.md), the scalar kernel in the one excited plane has $K_{1,12}(0)=1$ by the flat-factorization formulas at zero. Every path, including winding paths, fixes its plaquette matrix under conjugation. The complete first term per site therefore equals $2\sin^2(F/2)$ and the local completion adds $2[1-\cos(F/2)]^2$. The canonical action per site is exactly $4[1-\cos(F/2)]$. The [positive square-root reference](../../stage40_20261124/reference/positive_compact_reference.md) gives the same value: each transported Cartan curvature is constant and the paired square-root kernels evaluate on the constant mode, reproducing $K_{1,12}(0)$. Its exact opposite gauge compensator is consequently zero here. For the [21 local curvature rows](../../stage40_locality_20261124/extraction/covariant_complete_extraction.md), the unique nonzero representative is $\operatorname{tr}\{[(U_{12}-U_{12}^{-1})/(2i)]^2\}$. Its value is $2\sin^2(F/2)=1-\cos F$. The 46 mass and derivative rows vanish at zero spinor. Thus even arbitrary running coefficients, together with the vacuum, produce only the three-dimensional scalar span of $1,\cos(F/2),\cos F$ on the stated backgrounds. For instance the physical tree and the canonical gauge term have equal quadratic Taylor coefficients; the coefficient of $F^4$ in their difference is $1/96-1/7776=5/486$.

To rule out arbitrary coefficients, put $P(x)=(x-1)(x-\cos(\theta/2))(x-\cos\theta)$ and write $P(x)=\sum_{n=0}^3 c_n T_n(x)$ in the Chebyshev basis, where $T_n(\cos t)=\cos(nt)$. Weight the $n$th flux test by $c_n$. This kills all three candidate functions exactly, even when their coefficients depend arbitrarily on $g,m,N$. On the physical tree it gives $-324P(\cos(\theta/18))\ne0$, since $0<\theta/18<\theta/2<\theta<\pi$. If $R_g$ is the remaining scalar action after any such choice, (1) yields
$$
 \max_{0\le n\le3}\frac{|R_g(U_1(n\theta))|}{V_1}
 \ge \frac{324|P(\cos(\theta/18))|}{g^2\sum_{n=0}^3|c_n|}-C .
 \tag{2}
$$
The fixed torus can be arbitrarily large, and its strictly positive numerator is fixed before taking $g$ small. A uniform rooted scalar cap bounds each such per-site evaluation by the cap, up to the fixed site units. An all-degree joint Grassmann norm also dominates its zeroth coefficient.

These four test fields enter the actual real GOOD tube of the next block. Take each next output to be the polar side-three average of $U_1$. Its plaquette angle is $9F$, and the same short-loop argument puts $U_1$ within $C|F|$ of that output's staircase after the next forest gauge choice. The [canonical next stationary displacement, (20)–(21)](../../stage40_connected_20261124/compact/uniform_interacting_compact_component.md) tends uniformly to zero with the real curvature rectangle by simultaneous reduction of its auxiliary coefficient radius. Choose its real displacement less than one quarter of the prescribed positive GOOD angle; then choose $N$ still larger if necessary so that both the next curvature and the staircase displacement fit that rectangle and angle. The physical evaluation is at zero coarse increment. The fixed-radius GOOD norm of the proposed canonical interaction would therefore bound all four real evaluations, contradicting (2) as $g$ decreases. This obstruction concerns the specified gauge reference and its 68 source/extraction rows. A nonlinear classical reference retaining the full angle dependence of (1), or a class admitting that large field-dependent scalar explicitly, changes this hypothesis.
