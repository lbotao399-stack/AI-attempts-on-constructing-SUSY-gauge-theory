# Quadratic gauge error in the Ward comparison on the funded meshes

Use the original static Ward polynomials at the [interior times of the actual October schedule](funded_ward_times.md). The variable $z$ is the common complex bare mass. On a fine torus of side $N$ and volume $V=N^4$, let $Q_N(z)$ be the monic free thermal Pfaffian, with the same spatial and temporal spin seams as the interacting field. The Wilson stiffness is $\beta$. At fixed physical period take
$$
 r=\beta^{-1/3}(1+\log\beta)^2,\qquad
 \delta=\beta^{-2/3}(1+\log\beta)^5 .
$$
For each admitted time and each of its three Ward polynomials there are at most $CV\delta$ complex zeros in $|z|\le 2r$, counting multiplicity. The full and tiled polynomials have matching counts in sets of diameter at most $Cr\exp(-c A_N/\delta)$ there. The combined projection of these sets on the real axis for any $M_N$ times has length at most $CM_Nr\exp(-c A_N/\delta)$.

**The rooted resolvent.** Fix a gauge field with total plaquette price $E\le JV/\beta$ for fixed $J$. For each site $x$, work in the gauge rooted at $x$ from the [displaced-hop calculation, (2)](../signed_window/critical_mass_anchored_normalization.md). In this frame let $G_z$ and $G_z^{\rm flat}$ denote the Wilson inverses and let $\Delta$ be the actual Dirac matrix minus the flat one. The onsite parts cancel. At displacement $y$ write $R$ for the adjoint color rotation of a changed hop, with its real spin seam kept separately. The average over roots of $\|R-I\|_{\rm HS}^2$ is bounded by $C_J(1+d(y,0))^2/\beta$, where $d$ is the periodic lattice distance. This bound includes the centered-coordinate cut. The resolvent identity twice gives exactly
$$
 G_z-G_z^{\rm flat}
 =-G_z^{\rm flat}\Delta G_z^{\rm flat}
  +G_z^{\rm flat}\Delta G_z\Delta G_z^{\rm flat}.
$$
Take the diagonal trace at $x$ before summing over roots. Each free propagator acts as identity in color space. In the first term the color trace of the single changed hop is
$$
 \operatorname{tr}(R-I)=-\tfrac12\|R-I\|_{\rm HS}^2
$$
for both orientations because $R$ is real orthogonal. The spin projectors have norm one. Bounding the product of two neighboring free kernel norms by half the sum of their squares costs at most an absolute factor in the displacement weight. Let $P_x$ denote orthogonal projection onto the spin-color fiber at $x$. For the second term, Schatten Cauchy–Schwarz bounds the absolute root trace by
$$
 \|P_x G_z^{\rm flat}\Delta\|_{\rm HS}\,\|G_z\|\,
    \|\Delta G_z^{\rm flat}P_x\|_{\rm HS}.
$$
Each block of either outer factor sums at most eight hops. Squaring costs at most eight times the sum of their squared norms. Averaging over $x$ then applies the same squared-chord estimate in each term. This argument uses the gauge rotation for the root whose diagonal is being computed; the operator norm in the middle is gauge invariant. Cauchy–Schwarz in $x$ gives
$$
 \frac{|\operatorname{Tr}(G_z-G_z^{\rm flat})|}{V}
 \le \frac{C_J}{\beta}(1+\|G_z\|)
 \sum_{\substack{y\ \mathrm{periodic}\\\mathrm{displacements}}}
 (1+d(y,0))^2\|G_z^{\rm flat}(y)\|_{\rm HS}^2 .                    \tag{1}
$$

**Integration from infinite mass.** Let $s=|z|$, and take $|\arg z|\le\pi/2-\eta$, $0<\eta\le\pi/6$. The flat Fourier eigenvalues $\lambda$ at zero mass have nonnegative real part and modulus bounded below by a constant times the distance of the momentum to zero in the Brillouin torus. Elementary plane geometry gives $|z+\lambda|\ge\sin(\eta/2)(s+|\lambda|)$. The flat inverse symbol therefore costs at most $C/[\eta(s+|p|)]$ at momentum $p$ in the centered Brillouin zone. Its first lattice difference quotient costs at most $C/[\eta^2(s+|p|)^2]$ by resolvent subtraction and the uniformly bounded difference quotient of the Dirac symbol. The neighboring denominators are comparable for $s\ge N^{-1}$. Parseval with the coordinate sine weights as in the [rooted calculation, (3)](../signed_window/critical_mass_anchored_normalization.md) bounds the sum in (1) by
$$
 C\eta^{-4}(1+|\log s|)\quad (N^{-1}\le s\le1),\qquad
 C\eta^{-4}s^{-2}\quad(s\ge1).
$$
Accretivity gives $\|G_z\|\le1/\operatorname{Re}z\le C/(s\eta)$. The real logarithmic derivative of the Pfaffian modulus along a ray is half the real part of the phase of the ray times the resolvent trace. The ratio to $Q_N$ tends to one at infinity and both polynomials are zero-free on these rays. Integrating (1) from infinity down to $s$ gives
$$
 \left|\log\frac{|\operatorname{Pf}(C D_W(z))|}{|Q_N(z)|}\right|
 \le C_J V\beta^{-1}\eta^{-5}\big(1+|\log\min(s,1)|\big)^2 .      \tag{2}
$$
Here $C$ in the Pfaffian is the original unitary charge matrix. On $|z+4|>20$ the eight hops have total norm at most eight. Both inverse norms cost $C/|z+4|$ and the flat difference quotient costs $C/|z+4|^2$. Integration along rays about $-4$ gives the bound $C_J V/\beta$ throughout this exterior.

**Continuation to the pressure disk.** For $P$ equal to one undivided Ward polynomial with vacuum power $k$, use the [original rational function](../signed_window/critical_mass_true_ward_mass_anchor.md) $H_N(z)=(z+4)^lP(z)/Q_N(z)^k$, with $l=t,2t,2t+1$ for the mixing projection, numerator and determinant respectively. Let $\eta=(1+\log\beta)^{-1}$ at sufficiently large $N$. On the exterior and the wedge $|\arg(z-r/4)|<\pi/2-\eta$, (2) gives the uniform upper
$$
 \log |H_N|\le U=C\big[V\beta^{-1}(1+\log\beta)^7+N\big].
$$
In the wedge $\operatorname{Re}z>r/4$. Bounded-mass source inverse factors cost at most $4/r$ and the compensating power costs $e^{CN}$ there on bounded disks. In the unbounded exterior the shortest hopping path cancels the power of $z+4$. On $E>JV/\beta$ use the pure exponential price tail at fixed $J$, chosen large enough to absorb $e^{CV}$ in the rough-field estimate. On bounded wedge disks the free Pfaffian is bounded below by $e^{-CV}$ independently of the wedge angle, since the real part of the free symbol is the Wilson scalar plus $\operatorname{Re}z$. The thermal sum of its negative logarithm per site is bounded. The same exterior Neumann bounds apply to the rough fields. This gives one common upper over the stated times. The leading coefficient at infinity has absolute logarithm $o(N)$ uniformly there.

The fixed chain of disks in the exterior gives a point $z_0$ in a fixed small disk around the positive real axis with $\log|H_N(z_0)|\ge-C(U+N)$. For $\alpha=\pi/(\pi-2\eta)$ the map $u=((z-r/4)/(7r/4))^\alpha$ takes the wedge to the right half-plane and $2r$ to one. Its Green function at that point is $\log|(u+1)/(u-1)|$. On the circle $|z-2r|=r/4$ it is bounded above by an absolute constant, uniformly for $1\le\alpha\le3/2$. On the fixed disk containing $z_0$ it is at least $cr^\alpha$, by taking this disk strictly inside a common sector about the positive axis. Comparison with the upper $U$ on the boundary of the wedge punctured by the small circle gives a point $|z_*-2r|\le r/4$ with $\log|H_N(z_*)|\ge-C(U+N)r^{-\alpha}$. Since $(\alpha-1)|\log r|$ is bounded, $r^{-\alpha}\le C/r$. In particular
$$
 (U+N)/r\le C V\delta,\qquad r^2(1+\log\beta)=\delta.
$$

For the small disk retain the zero-free pressure multiplier $e^{-kAVz}/(Z_v/Z_{\rm g})^k$, where $A$ is the free massless scalar tangent, $v=1/\beta$, and $Z_v,Z_{\rm g}$ are the physical and pure vacua. The good-field estimate (2) on the **positive real ray with fixed angle allowance** at $v$, plus the same rough-field estimate, gives
$$
 Z_v/Z_{\rm g}\le Q_N(v)\exp[C V\beta^{-1}(1+\log\beta)^2].
$$
The free log modulus at $z_*$ minus its value at zero and its linear tangent $AV\operatorname{Re}z_*$ costs at most $CV(r^2+r/N)$ by the flat thermal squared inverse bound along that segment. At $v$ the corresponding first-order cost is at most $CVv$. Hence the pressure-adjusted $P$ at $z_*$ has log modulus at least $-CV\delta$.

The [small-disk upper at the positive comparison mass](../signed_window/critical_mass_true_ward_anchor_pressure.md) bounds the pressure-adjusted log modulus on $|z|\le40r$ by
$$
 C V\big[v+(r+v)\beta^{-1/2}(1+\log\beta)
             +(r^2+v^2)(1+\log\beta)\big]+C\log N\le C'V\delta.
$$
This uses the real trace estimate at $v$ on the action cap and the all-field squared Hilbert–Schmidt bound $CV(1+\log\beta)$. It integrates the real positive Pfaffian at $v$ directly; the comparison of $Z_v$ to the free Pfaffian was needed for the lower. The pressure multiplier costs at most $e^{CVr}$ in the full-versus-tiled error because $Z_v/Z_{\rm g}\ge1$.

Apply [Jensen, Harnack and the projected polynomial calculation](funded_ward_local_zeros.md) on $w=z/r$ with log cost $CV\delta$ and perturbation at most $e^{-VA_N/3}$. Its Jensen circle counts all zeros in the larger disk $|w|\le16$. Its regular local lemniscates give the claimed matching on components meeting $|w|\le2$. For any bounded sequence $b_N$, fixed $p\ge1$, and masses $m_N=-b_N/\beta+x/\beta^p$, the exceptional length in each bounded interval of real $x$ is at most $C\beta^p M_Nr\exp(-c A_N/\delta)$. With $\beta\delta=o(A_N)$ and $A_N=o(\beta)$ these lengths are summable even for $M_N=N$. For example take $A_N=\beta^{1/2}$. At almost every fixed $x$, all admissible times eventually retain the signs of the full Ward polynomials on the tiled ensemble with relative error at most $e^{-VA_N/5}$. A sign change of the numerator in the physical mass window remains to be established.

[Independent AI review of the quadratic trace comparison and sector endpoint](funded_ward_sector_review.md)
