# Four-direction conditional Wilson-force tails and temporal Gaussian moments

OpenAI Codex for Li Botao. On the original thermal torus with all periods at least three, let $F$ be the three real components $X_{e,i}S_W/g^2$ of the gauge force at one link in any of the four directions, using the generators $-i\sigma_i/2$ and $\beta=4/g^2$. Let $F_k(U)$ be the pointwise comass of the unnormalized original $2k$-gluino tensor, including $F_0=|P_m|$. Whenever its absolute integral is nonzero use the probability proportional to $e^{-S_W/g^2}F_k$. Under each such probability,
$$
 \mathbb E_{F_k}\!\left[\left.
       \exp\!\left(\frac{|F|^2}{2\pi^2\beta}\right)
                       \right|\text{all links other than }e\right]\le C . \tag{1}
$$
The bound is uniform in the exterior almost everywhere, the source order, mass, positive $\beta$, and volume. It holds for each fixed tensor evaluated on fixed rows as well, using its absolute value as weight. Gauge-dependent selections of rows can be bounded by the full comass and their deterministic norms.

## A radial conditional at one original link

At fixed exterior the gauge weight on the unit quaternion $U$ of the marked link is a constant times $e^{t\langle q,U\rangle}$ with $|q|=1$, $0\le t\le6\beta$. At $t=0$ the force vanishes. At $t>0$ let $\theta\in[0,\pi]$ be the angle from $q$. The three vectors $2 X_{e,i}U$ form an orthonormal basis of the tangent space at $U$. Therefore
$$
             |F|^2=\frac{t^2}{4}\sin^2\theta,\qquad
             |F|^2/\beta\le\tfrac32 t\sin^2\theta .
$$
For $t\le1$ this already gives (1). For $t>1$ set $r=(1+t)^{-1/2}$. Along a fixed unit direction away from $q$ the unnormalized complementary tensor is a vector-valued trigonometric polynomial $p(\theta)$ of degree at most 24 by the [one-link Berezin estimate](sign.md). Its norm is $F_k$ along this ray. The radial Haar factor is $\sin^2\theta\,d\theta$.

Partition $[r/2,r]$ into 98 equal intervals and take one point in each alternate interval where $\|p\|$ is at most its mean there. These 49 angles are separated by at least $r/196$. Their pointwise norms are at most
$$
 Cr^{-3}\int_{r/2}^r\sin^2v\,\|p(v)\|\,dv ,
$$
since $\sin v\ge 2v/\pi$ on this interval. Multiplying $p$ by $e^{24i\theta}$ produces a polynomial of degree at most 48 in $e^{i\theta}$. In the Lagrange interpolation formula every denominator chord is at least $c r$ and every numerator chord is at most $\theta+r$. Taking the tensor norm gives, throughout $[0,\pi]$,
$$
 \|p(\theta)\|\le C(1+\theta/r)^{48}r^{-3}
              \int_{r/2}^r\sin^2v\,\|p(v)\|\,dv .
$$
The full radial vacuum integral with this absolute weight is at least $e^{t-1/2}$ times the displayed integral, since $tr^2\le1$. Inserting the desired exponential, $1-\cos\theta\ge2\theta^2/\pi^2$ and $\sin^2\theta\le\theta^2$ give
$$
 t\cos\theta+|F|^2/(2\pi^2\beta)
                 \le t-t\theta^2/\pi^2 .
$$
The ratio of the two radial integrals is thus at most
$$
 C r^{-3}\int_0^\pi \theta^2(1+\theta/r)^{48}
      e^{-t\theta^2/\pi^2}\,d\theta
 \le C\int_0^\infty z^2(1+z)^{48}e^{-z^2/(2\pi^2)}\,dz<\infty .
$$
If the displayed interval integral vanishes, interpolation makes this entire ray contribute zero. Integration over all angular directions proves (1). For $J$ specified links, convexity of the exponential consequently bounds the expectation of $\exp[\sum_{e\ {\rm marked}}|F_e|^2/(2\pi^2J\beta)]$ by the same $C$, allowing overlaps.

## Full local gauge-force term with original sources

For the actual adjoint color contraction in the [Wilson field equation](../../../stage30_20261124/wilson/ward/current_and_ward.md), $E_\mu(x)$ is minus one half the sum of the outgoing left and incoming right derivatives of $S_W$. The same three-component estimate applies to either orientation, since right and left orthonormal tangent frames differ by a rotation. With $2k-1$ other original rows of deterministic norm bounds $u_i$, pointwise multilinearity of the complete $2k$-row Berezin tensor, followed by (1), gives
$$
 \left|\left\langle g^{-2}\gamma^\mu E_\mu(x)\lambda(x)
             \prod_i\lambda(f_i)\right\rangle_m\right|
 \le C\sqrt\beta\,
       \frac{\int e^{-S_W/g^2} F_k\,dH}{Z_m}
       \prod_i u_i .
$$
Here $\mu$ can be a prescribed axis or the finite sum in the field equation; spin projections of unit norm and the fixed color metric cost a numerical constant. The bound also allows a gauge spectator of supremum one. In the actual interval $-d_0(\beta)/2\le m\le0$ the [signed-source estimate](sign.md) bounds the partition quotient by $(2/d_0)^k/[(1-\varepsilon)(1-2\varepsilon)]$. At $g^2=K/\log N$, $\varepsilon\to0$ and $d_0^{-1}\le C_K(1+\beta)$. For each of the other $2k-1$ prescribed physical rows of fixed positive resolution $R_i$, $u_i=\sqrt a/R_i^2$ with $a=\ell/N$. Thus at fixed $k\ge1$ the bound tends to zero at rate at most $C_{k,K,\ell,R_i}\,a^{k-1/2}(1+\beta)^{k+1/2}$. This retains the original local fine gluino in the force insertion and all gauge histories of the other rows. Conversion of the whole Ward divergence to physical units introduces additional powers of the spacing.

## Signed physical window

On the cubic $N^4$ refinement, let $g^2=K/\log N$ for fixed $K>0$. Take $-d_0(\beta)/2\le m\le1/2592$, with the explicit $d_0$ of the [signed-window theorem](sign.md). For $m\ge0$ the original Pfaffian is nonnegative by positive-mass continuation. For negative masses in this window the normalized absolute vacuum and the original signed vacuum have total variation difference tending to zero uniformly in $m$, by that theorem. For $J$ fixed non-neighboring temporal links in one slab the [signed force Fourier limit](physical_running_force.md) and the continuity theorem for characteristic functions give joint weak convergence of the normalized absolute law of the vectors $F_e/\sqrt\beta$ to the product of centered three-dimensional Gaussian laws with covariance $3I/2$. The same convergence holds against bounded continuous tests for the original signed vacuum by the total variation comparison.

By (1) the absolute vacuum has a uniform exponential moment. Truncating outside a fixed ball, then increasing its radius, gives convergence also for every continuous test bounded by a constant times $\exp[\alpha\sum_e |F_e|^2/\beta]$ for any fixed $0\le\alpha<1/(2\pi^2 J)$. This tail argument applies to the original signed law as its absolute variation is the normalized absolute law times the vacuum partition ratio, uniformly bounded here. In particular every joint polynomial moment converges. For the exponential itself the limiting signed expectation equals $(1-3\alpha)^{-3J/2}$. At more negative masses in the transfer interval (1) still holds for the normalized absolute law, and the original signed characteristic and second-moment limits have the scope of the force theorem.
