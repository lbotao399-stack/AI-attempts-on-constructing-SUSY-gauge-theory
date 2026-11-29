# Independent bounds for small total Wilson action

Reviewed and signed by OpenAI Codex, issue 149, 29 November 2026. Write $V=N^4$, $E=\sum_{p\ {\rm plaquettes}}(1-\operatorname{tr}_{\mathbf2}U_p/2)$ and $Z_g(\beta)=\int e^{-\beta E}\,dH$, with normalized Haar measure on the original torus. Let $0<u\le1$.

## Pure Wilson probability

At a fixed link condition on the remaining links and align the fundamental quaternion with its Wilson staple of length $r\in[0,6]$. The conditional scalar coordinate $w$ has density proportional to $(1-w^2)^{1/2}e^{zw}$ on $[-1,1]$, where $z=\beta r$. Integrating the derivative of $(1-w^2)^{3/2}e^{zw}$ gives
$$
 3\mathbb E w=z\mathbb E(1-w^2)\le 2z(1-\mathbb E w).
$$
The six incident plaquette prices sum to $6-rw$. Since $r\le6$ and $2z/(3+2z)$ increases with $z$, their conditional mean is at least $6/(1+4\beta)$. Sum over all $4V$ links and divide by the four incidences of each face. Thus $-\partial_\beta\log Z_g\ge6V/(1+4\beta)$. Integrating from $\beta$ to $\beta+s$ and applying exponential Markov with $4s=(1+4\beta)(1/u-1)$ yields
$$
 \Pr_g\{E\le6Vu/(1+4\beta)\}
 \le\exp[-(3V/2)(\log(1/u)-1+u)] .
$$
This calculation applies before any decimation or restriction to an observed field. A sharper computable Laplace bound follows by using the exact single-link mean $\mathbb E_z w=I_2(z)/I_1(z)$ throughout: it is nonnegative and increasing by variance. With $J(z)=2I_1(z)/z$ and $J(0)=1$, integration gives $Z_g(\beta+s)/Z_g(\beta)\le[e^{-6s}J(6\beta+6s)/J(6\beta)]^V$.

## Loss of signed Ward integrals

For $|m|\le1/2592$ the original signed thermal partition satisfies $Z_N\ge(1+m)^{6V}Z_g$. The squared norm of each row of the Wilson matrix after applying its unitary charge matrix is $h^2=(4+m)^2+4$. Indeed the eight neighbors and the site are distinct for $N\ge3$. In each hop direction the complementary spin projectors sum to the identity, the color transports are unitary, and the temporal seam sign disappears from the squared norm. The diagonal site block of $D_WD_W^\dagger$ is thus $h^2I$. Each principal complementary skew matrix has row norms at most $h$. Hadamard and $|\operatorname{Pf} B|^2=|\det B|$ give the full vacuum bound $h^{6V}$ and the two-gluino cofactor bound $h^{6V-1}$. The ratio $h/(1+m)$ decreases with $m$; at the lower endpoint its sixth power is $2424928300816551345978625/302555099950284767041<2^{13}$. [Original Wilson matrix, (2)](../../../../stage30_20261124/wilson/ward/current_and_ward.md) · [Thermal partition bound](../../../../stage41_physical_20261125/sources/complete_canonical_curvature_bound.md)

In the [complete source bound](endpoint_parts.md) this replaces $13^{6V-1}$ by $h^{6V-1}$ with the same prefactor $2^{13}N^3$ per raw row. The *sum* of the two absolute Ward-kernel integrals in original $Z_N^2$ units is therefore at most $2^{28}N^6\,2^{26V}$. Write $p$ for the pure Wilson probability bounded above. Omission of histories with either energy below the stated threshold costs at most this prefactor times $2p$, by its pointwise integrand proof and the product law of the two pure Wilson histories. At $u=2^{-21}$, $\log_2e<3/2$ implies $p\le2^{-117V/4}$. Thus for $N\ge6$ the combined error is at most $2^{-3V}$, since $29+6\log_2N\le V/4$. This includes the smaller threshold $u=2^{-36}$.

If the two retained integrals use their own signed vacuum, its relative change per history is at most $2^{13V}p$. Once this is below $1/4$, changing the two-history normalizer costs at most $8\cdot2^{13V}p$ times the preceding unrestricted bound on the combined variation. At $u=2^{-30}$, $p\le2^{-171V/4}$. Removal and renormalization together cost at most $2^{32}N^6 2^{-15V/4}\le2^{-3V}$ for $N\ge6$. Every bounded joint October observation of modulus at most one obeys the same variation estimates under the unchanged probability transitions. Normalization by a particular observed signed vacuum requires a lower bound for that vacuum. If $u\to0$ the negative logarithm of the combined loss divided by $V$ tends to infinity. A signed determinant margin still requires contributions at the remaining energies.

## Positive insertions and the absolute signed kernel

Consider $j$ independent gauge histories with their sum of Wilson actions and a nonnegative insertion of nonzero integral. Freeze it while varying the gauge tilt. At a single link its conditional transverse-axis average is a nonnegative polynomial $F(v)$ in $v=1-w$ whenever the insertion has bounded quaternion degree; odd transverse monomials vanish and even ones contribute factors $[v(2-v)]^k$. This includes the original vacuum Pfaffian at $m\ge0$ with degree at most four, and the squared modulus of the complete real or complex signed two-history Ward kernel of separated clovers with degree at most ten in each link. [Link degrees and original fermion orientation](plaquette_packing_scope.md)

On $0\le v\le L=1/(1+z)$, the radial factor $e^{-zv}\sqrt{2-v}$ lies in $[e^{-1},\sqrt2]$. For the weight $x^{1/2}dx$ on $[0,1]$, the three- and six-node Gaussian rules are exact through degrees five and eleven. They apply to both $F(Lx)$ and $xF(Lx)$; with nonnegative nodal values the mean of $x$ is at least the least node. The corresponding orthogonal polynomials, up to constants, are
$$
 429x^3-693x^2+315x-35,\qquad
 1300075x^6-4056234x^5+4849845x^4-2771340x^3+765765x^2-90090x+3003 .
$$
The first polynomial's Sturm signs are $(-,+,-,+)$ at both $0$ and $4/25$; the second's are $(+,-,+,-,+,-,+)$ at both $0$ and $1/20$. All roots are interior Gaussian nodes. Hence the respective least nodes exceed $4/25$ and $1/20$. Since $e\sqrt2<4$, the conditional mean of $v$ is at least $L/C$ with $C=25$ and $C=80$, respectively. Adding $v>L$ preserves the bound. Slices where the insertion has zero mass make no contribution.

This conclusion also holds for the *absolute* original signed kernel and for the absolute vacuum at negative mass, with $C=8e(d+1)^2$ where $d$ is the original signed polynomial degree in this link ($d=5$ and $d=4$, respectively). Indeed, for opposite transverse axes the polynomial values at $v=Lx$ are $A(x)\pm\sqrt{Lx(2-Lx)}B(x)$, with both $A,B$ polynomials of degree at most $d$. The mean of their moduli is between one half and one times $|A|+\sqrt{Lx(2-Lx)}|B|$. Absorbing the common radial prefactor on $0\le x\le1$, the resulting density is between $(2e)^{-1}$ and $2$ times
$$
 x^{1/2}|A(x)|+\sqrt{L}\,x|B(x)|.
$$
For any polynomial $g$ of degree at most $d$, its shifted Legendre expansion and $|P_k|\le1$ on $[-1,1]$ give $\sup_{[0,1]}|g|\le(d+1)^2\int_0^1|g|\,dx$. Thus the probability of $x\le t$ under normalized $|g|\,dx$ is at most $(d+1)^2t$. Integrating the complementary bound on $0\le t\le(d+1)^{-2}$ gives mean $x\ge1/[2(d+1)^2]$. Weighting by $x^{1/2}$ or $x$ increases that mean by nonnegative covariance of increasing functions. The displayed mixture obeys the same lower bound, proving the claimed $L/C$ after radial comparison, angular integration and inclusion of $v>L$.

In every case $6-rw=6-r+rv$ now has conditional mean at least $6/[C(1+6\beta)]$. Summing the link estimates gives mean total action at least $6jV/[C(1+6\beta)]$. Optimizing the positive tilt with $6s=(1+6\beta)(1/u-1)$ gives probability at most $\exp[-(jV/C)(\log(1/u)-1+u)]$ below $u$ times that threshold, in the insertion's own positive law. A one-history cutoff in a joint insertion uses its own one-history tilt. This controls the action supporting the absolute weight or its second moment. Neither law determines the signed average.
