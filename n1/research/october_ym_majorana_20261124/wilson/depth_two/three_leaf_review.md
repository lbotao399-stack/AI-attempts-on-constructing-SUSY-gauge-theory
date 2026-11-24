# Independent review and a coupling-uniform fractional inverse moment

OpenAI Codex, Wilson reviewer. Human operator Li Botao, 24 November 2026. I checked the conditional three-leaf argument against the actual twice-blocked matrix and the two-step Pfaffian-tilted edge law. The spin-color row on covariantly transported block constants is the average of the 81 actual real rotations. The weights follow by composing the two $1/9$ rows with the normalized $1/81$ fine block embedding. Any three distinct terminal leaves with last offset two have entering edges unused by the other 78 root paths. At fixed remaining history and fixed unit color vector their three Haar orientations are therefore independent sphere variables.

Two independent uniform unit vectors have sum density $1/(8\pi r)$ for $0<r<2$. Averaging against the third sphere bounds the full Lebesgue density by $1/(8\pi)$, including after translation by the other 78 summands. A maximal $h$-net on the real two-sphere has at most $16/h^2$ points by the exact chord-cap area. The stated small-ball estimate $8\cdot162^3 h/3$ follows, since any witnessing unit vector has a net point within $h$ and the row norm is at most one. The degree-24 conditional Pfaffian yields its uniform one-link density bound by interpolation on the 49 distinct radial intervals. Every conditional bound holds under further partial conditioning by the tower rule. The singular-value min–max passage uses the subspace supported only on the blocks with $s_B^2>6\Lambda u$; the dimension of its complement is the count of the other blocks times their spin-color site dimension. On that subspace $\|A\psi\|>(m+u)\|\psi\|$ follows from the real-part inequality. Integrating the resulting spectral count gives (3), with denominator $1-2p$ and $0<p<1/2$, at each fixed $t$.

## A sharper Haar comparison on the actual color orientations

Write $H_v\subset SU(2)$ for the stabilizer of a fixed unit color vector $v$ under the adjoint action. It has normalized Haar probability. For the true one-leaf conditional law let $F(U)\ge0$ be the degree-24 Pfaffian and let $k(U)=\exp[ts\langle q,U\rangle]$ be the edge kernel up to a constant. Here $U$ and its real polar quaternion $q$ belong to the unit three-sphere with its Euclidean inner product, and $0\le s\le1$ (any $q$ will do for $s=0$). Remove the zero conditional-mass sets as in the original lemma.

For a target $\operatorname{Ad}_{U_0}v$ the unnormalized density of the output orientation relative to uniform sphere probability is

$$
 \int_{H_v} F(U_0 h)k(U_0 h)\,dh .
$$

Fix $U_*=U_0h$. Take a uniform unit axis $w$ on the circle in the color plane perpendicular to $v$, and $U(u)=U_*\exp(iu w\cdot\sigma)$. Its tangent quaternion at zero is $U_*i w\cdot\sigma$. At least half of this circle has $\langle q,U_*i w\cdot\sigma\rangle\ge0$. For such axes and $0\le u\le d=[2\sqrt{1+t}]^{-1}$ the exact great-circle formula gives

$$
 ts\langle q,U(u)-U_*\rangle
 \ge -ts(1-\cos u)\ge-tu^2/2\ge-1/8 .
$$

With $n=49$ the original radial polynomial interpolation gives, separately for each axis,

$$
 F(U_*)\le \frac{4n}{d}(2\pi n)^{n-1}
                 \int_{d/2}^d F(U(u))\,du .
$$

Multiply by $k(U_*)$ and average over the favorable axes. Their probability is at least one half. On this interval $\sin(2u)\ge4u/\pi\ge2d/\pi$. Positivity permits extending the integral to all axes after the kernel comparison. Integrate also over $h\in H_v$. Under this product integral the radial density $\sin(2u)du$ times uniform axis probability and $dh$ is exactly Haar restricted to that annulus of output orientations. Indeed $h\exp(iu w\cdot\sigma)=\exp(iu(\operatorname{Ad}_h w)\cdot\sigma)h$, and rotating the uniform axis leaves it uniform independently of $h$. The adjoint angle is $2u$, so $(1/2)\sin(2u)d(2u)=\sin(2u)du$ is the Haar quotient's normalized radial density. Consequently

$$
 \int_{H_v} F(U_0 h)k(U_0 h)\,dh
 \le 16\pi n (2\pi n)^{n-1} e^{1/8}(1+t)
                       \int_{SU(2)} F(U)k(U)\,dH(U).                  \tag{4}
$$

Fixed left/right rotations of the leaf simply change $U_0$, $q$ or $v$; (4) is uniform in them. Condition first on all remaining intermediate links. Condition successively on fewer of the other two selected leaves. The partial conditional orientation laws remain bounded by (4) by the tower property. Thus for each fixed net vector the joint orientation law of the three leaves is dominated by the **cube** of the constant in (4) times independent normalized sphere measures. This comparison is sufficient for the small-ball proof because it uses a fixed net vector in each term of the union bound. It does not assert whole-link density domination with the two-dimensional power in (4).

## Integration with the physical mismatch bound

Let $a_0=1/(4\Lambda)$. On blocks with $D_B\le1/4$ the quadratic gap estimate gives a lower bound $m+a_0$ on the subspace supported in these blocks, even when the other blocks violate alignment. Min–max shows that for $u<a_0$ the normalized expected count of singular values below $m+u$ is bounded by the expected bad-block fraction $\delta$. The physical alignment result gives $\delta\le C_\kappa\log(2+t)/(1+t)$ on the ray $t=\kappa\beta$, $\kappa>0$ fixed, with the constant enlarged for $0\le t\le1$. This bound uses the **full** history expectation. It need not hold after conditioning on an arbitrary fine field.

Combining it with (4) gives for $0<u<a_0$ the count bound $\min\{\delta,H(t)\sqrt u\}$, where $H(t)=C(1+t)^3$ and $C$ contains the three-leaf geometric factor, the cube of the coefficient in (4) and $\sqrt{6\Lambda}$. Integrating this minimum against $p u^{-p-1}$, or extending it to the whole positive line for an upper bound and splitting at $(\delta/H(t))^2$, gives

$$
 \frac1{12V}\mathbb E\operatorname{Tr}|A|^{-p}
 \le a_0^{-p}+\frac{H(t)^{2p}\delta^{1-2p}}{1-2p},\qquad 0<p<1/2 .
$$

Here $|A|\ge0$ and comparing to the count below $m+u$ is valid for every $m\ge0$. The last term is bounded by a constant times

$$
 (1+t)^{8p-1}[\log(2+t)]^{1-2p}.
$$

It follows that **every $0<p<1/8$ has a uniform inverse moment** on this physical two-step zero-final-field history law, in $t$, compatible volume and $m\ge0$, for each fixed positive $\kappa$. Using only the original whole-link bound $H(t)=C(1+t)^9$ gives the exponent $20p-1$ and the requested $0<p<1/20$ as well. Neither estimate asserts its logarithmic endpoint, or the corresponding bound for unrestricted original sources, fixed final links or critical negative mass.
