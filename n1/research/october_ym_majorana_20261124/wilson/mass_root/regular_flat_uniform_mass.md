# Uniform mass displacement over all regular thermal holonomies

Take the [regular-flat matrix](regular_ward_hierarchy.md) on the thermal $N^4$ torus, with $t/N$ in a compact subinterval of $(0,1/2)$ and $|m|\le M_0/N^4$ for fixed $M_0$. The neutral gauge harmonic is absent in this normal matrix. Allow every regular Cartan holonomy and every approach to a charged gluino zero for which the propagator is defined. Write $b^{\rm reg}$ for the temporal projected ratio $C_{\gamma S}^{\rm reg}/C_{\gamma\chi}^{\rm reg}$. There are strictly positive constants $c,C$, independent of all four holonomy angles, such that for sufficiently large $N$,
$$
 cN^{-4}\le C_{\gamma\chi}^{\rm reg}\le CN^{-4},\qquad
 cN^{-4}\le b^{\rm reg}-m\le CN^{-4}.                         \tag{1}
$$
The same bounds persist after averaging numerator and denominator against any common positive angular measure, including a weight containing the regular flat Pfaffian, whenever the resulting measure is nonzero and finite. This is a bound on the regular normal Gaussian contribution to the actual toron expansion.

For each charged color let $q=(2\pi n+2\alpha\boldsymbol\theta)/N$ be its principal spatial momentum and $x=e^{2i\alpha\theta_0}$ its temporal twist. Use $M(q),u,E_g,E_f,d_q$ of the [exact time kernels](separated_ward_refinement.md). Oppositely shifted fermion and gauge fields have image factors from (3) of the [angular calculation](regular_ward_hierarchy.md). In its notation $r=e^{-NE_g},s=e^{-NE_f}$ and
$$
 D=|1-rx|^2|1+sx|^2,\quad
 DP=1-rs+(s-r)\Re x,\qquad DQ=(1-rs)\Re x+(s-r).
$$
Hence $D(P+Q)=(1-r)(1+s)(1+\Re x)$ and $D(P-Q)=(1+r)(1-s)(1-\Re x)$. In particular $P\ge|Q|$ at every nonsingular momentum. The leading image product $ac+bd$ exceeds $ad+bc$ because $(a-b)(c-d)\ge0$ for $t\le N/2$. The sum of the two positive inverse hyperbolic sines exceeds their absolute difference. Inserting these facts in the exact angular formula proves $\operatorname{Re}H(q)\ge0$ for every angle, mode, and color. An [independent direct sum](verify_regular_flat_uniform_mass.py) checks the real image formula on 135 twisted time grids. The neutral sector has the ordinary image formulas with its constant magnetic mode removed. A spatially zero charged momentum contributes zero whenever its vector-potential frequencies are nonsingular because its magnetic curl vanishes there.

Put $k=N|q|$. For $0<k\le1$, one has $M(q)\le Ck^2/N^2$, $\sinh E_g,\sinh E_f\ge ck/N$ by (2) of the time-kernel calculation; the fermion estimate follows also directly from the spatial sine squares in $2u(\cosh E_f-1)=(m+w)^2+\sum_j\sin^2 q_j$. The shifted denominators satisfy
$$
 |1-rx|\,|1+sx|\ge c k.
$$
Indeed one factor is at least one according to the sign of $\Re x$, and the other is at least its untwisted difference from one, $1-r$ or $1-s$, both at least $ck$ in this range. This bounds both $|P|$ and $|Q|$ by $C/k$. The image numerators are bounded by two. Thus $0\le\operatorname{Re}H(q)\le C/N$, uniformly even as the temporal gluing approaches an exceptional gluino. For $k\ge1$, both image denominators are bounded below by a positive constant. On the whole principal cube $E_g,E_f\ge c|q|$: near zero use the sine bound above, and elsewhere the Wilson term or a nonzero spatial sine supplies a uniform gap. Hence the image factors give
$$
 0\le \operatorname{Re}H(q)\le C N^{-1}(1+k)^2 e^{-c k}
 \quad (k\ge 1).
$$
The same shell bound holds in the neutral sector, with zero contribution at its removed spatial zero mode. Shifted spatial integer shells have at most $C(1+j)^2$ points for $j\le k<j+1$, uniformly in each twist. Summing the upper bounds with $N^{-3}$ gives the upper susceptibility estimate in (1). In the neutral sector retain just the mode $(2\pi/N,0,0)$. Its $N H(q)$ tends uniformly to the strictly positive function $2\pi\cosh((1-2t/N)2\pi)/\sinh(2\pi)$ by the explicit periodic and antiperiodic kernels. The neutral color has fixed weight $1/3$, proving the lower estimate.

The two temporal projection traces at any flat have $C_{\gamma T}^{\rm reg}=0$ and $C_{\gamma S}^{\rm reg}$ has mode weight $d_q\operatorname{Re}H(q)$. For each mode,
$$
 d_q-m=\frac{w^2+\sum_j(1-\cos q_j)^2-m^2}{2u},\qquad
 -C m^2\le d_q-m\le C k^4/N^4 .
$$
The same shell estimates bound the weighted numerator of $b^{\rm reg}-m$ above by $CN^{-8}$. The single neutral mode retained above has $d_q-m\ge cN^{-4}$, while the possible negative contribution of all other modes is at most $C m^2 C_{\gamma\chi}^{\rm reg}\le CN^{-12}$. Its weighted numerator is thus at least $cN^{-8}$. Divide by the first estimates of (1). Positivity of the regular Pfaffian on invertible flat backgrounds follows by pairing the shifted Wilson Fourier eigenvalues and continuation in positive mass; possible zeros carry no ordinary angular mass. The result also controls the limit along nonsingular approximations, independently of assigning individual inverse matrices at a zero.

**Core subtraction at general mass.** For each fixed $N$ and $|m|\le1/2592$, the identity for the [unweighted first angular coefficient](regular_ward_bare_zero.md) extends to the combination
$$
 R=C_{\gamma S}-d_0 C_{\gamma\chi},\qquad
a=R(0^+,m),\qquad d_0=m-\frac{m^2}{2(1+m)}.
$$
For a constant harmonic curvature pair, spatial gluino momentum is zero. Its separated scalar propagator equals $d_0F$, its temporal vector component is $-\delta F$, and the constant gauge curvature has zero centered time difference. Thus the two projected rows have exact ratio $d_0$ for **each** deterministic harmonic tensor. The exact-curl part of the central Gaussian gives $a$ times the vacuum, and its cross term with the harmonic part vanishes. The subtracted Gaussian core integrand therefore cancels after the displacement integral for every central toron radius, including $r$ of order $\sqrt g$. The replacement bound (2) of the bare-zero note works unchanged on the compact mass interval since the thermal center inverse has a gap and the original finite minors are polynomial. Angular integrability near a center follows because the potentially ambiguous small charged projector is bounded, while its spin contraction after subtraction vanishes at the center. All other shifted momenta are smooth there at fixed $N$. Consequently the right side of (1) of the bare-zero note with $P_m,R^{\rm reg},a$ in place of $P_0,C^{\rm reg}_{\gamma S},a$ gives the exact limit $\log(1/g)[R(g,m)-a]$. The same core argument gives $\log(1/g) C_{\gamma T}(g,m)\to0$ since its two Clifford traces vanish for every constant free scalar or vector gluino contracted with those curvatures, and for every regular flat. These fixed-$N$ coefficients do not supply an estimate for the unweighted remaining $d_0 C_{\gamma\chi}$ core at the finite tuned mass or for the interacting remainder on the logarithmic running sequence.
