# A detected thermal resonance with divergent sixth vacuum moment

Issue #305, C14. Input main `4c5eca75db969d1e115854f00fcf1255184fb0fc`. Li Botao, operator. OpenAI Codex, calculation. Let $s=\sigma_1(D)$ be the least singular value of the physical thermal adjoint overlap, $p=\operatorname{Pf}(CD)$ its vacuum density and $T_b$ the original terminal top-word density at $N=32b$, $b=3^j$. In every sufficiently fine finite box at every finite $\beta\ge0$ there is an open patch of the **index-zero** collar with the following bounds for all sufficiently small $u>0$:
$$
 \mathbb P_0(u/4<s<u)\ge c_{N,\beta}u^6,\qquad
 \mathbb P_{\rm top}(u/4<s<u)\ge c'_{N,\beta}u^4.                 \tag{1}
$$
Here the probabilities include the original gauge weight and are normalized respectively by the vacuum and full top integrals. On this patch, at invertible fields $T_b/p$ lies between two strictly positive cutoff-dependent multiples of $s^{-2}$. In particular
$$
 \mathbb E_0\,s^{-6}=\infty,\qquad
 \mathbb E_{\rm top}\,s^{-4}=\infty,\qquad
 \mathbb E_0\big[(T_b/p)^3\big]=\infty .                          \tag{2}
$$
These are divergences already on invertible fields, with the prescribed physical block rows. The constants in (1) need not be uniform in the cutoff.

## The winding of the two charged colors on the flat holonomy ball

Take four real holonomy deviations $\alpha$ in a small closed ball around zero. Use constant diagonal fundamental links with eigenangles $\pm\alpha_i/(2N)$ on the three spatial axes $i$ and $\pm(\pi+\alpha_4)/(2N)$ in time. In the two charged adjoint colors the fine thermal momenta nearest zero are $q=\alpha/N$ and $-q$. At $\alpha=0$ the [thermal cancellation](terminal_thermal_holonomy.md) gives eight zero spin-color modes and the next singular value is bounded below by $c/N$. For the last statement the free symbol is smooth away from its unique zero and grows linearly in distance near that zero; the nearest nonzero charged grid momentum and the neutral thermal grid have distances at least $\pi/N$.

On the eight-mode cluster use $D(1-D)^{-1}$ restricted to that subspace. Normality, the overlap circle and $\mathrm{chir}\,D\,\mathrm{chir}=D^*$ make this restriction skew Hermitian and chirality reversing. Its block from positive to negative chirality is a complex four-by-four matrix. On the flat family the cluster frames are the fixed spin/charged-color Fourier vectors. In one color the block is the lower-left spin block of
$$
 \frac{i\gamma^\mu\sin q_\mu}{R(q)-B(q)},\qquad
 B(q)=\sum_{\mu\ {\rm axes}}(1-\cos q_\mu)-1,\qquad
 R(q)^2=B(q)^2+\sum_{\mu\ {\rm axes}}\sin^2q_\mu ,
$$
where the contracted term uses the four Euclidean spin directions. The denominator is positive near zero. With the [November spin matrices](verify_overlap.py), its polar unitary is $i(\sin q_4\,1+i\boldsymbol{\sigma}\cdot\sin\mathbf q)/|\sin q|$, where $\boldsymbol{\sigma}$ are the three Pauli matrices and $|\sin q|$ includes time. The other color gives its negative. On any sufficiently small sphere about $\alpha=0$ the first map has winding of magnitude one: replacing the four sines by their arguments gives a nonvanishing homotopy, and the unit quaternion parametrizes $SU(2)$ once. Multiplication by the constant phase $i$ or the constant $-1$ leaves the winding unchanged. In detail the closed form $\operatorname{Tr}(g^{-1}dg)^3/(24\pi^2)$ on the unitary group integrates on this unit quaternion to $\pm1$: at its identity the three generators $i\sigma_i$ give antisymmetric trace of magnitude twelve, and the round unit three-sphere has volume $2\pi^2$. Translation invariance gives that density on the whole sphere. Closedness follows from the Maurer–Cartan equation and graded cyclicity, which gives $\operatorname{Tr}(g^{-1}dg)^4=0$. The trace adds on direct sums, hence the boundary winding has magnitude **two**. An invertible extension of the chiral block over the ball would extend its polar unitary, contrary to Stokes' theorem.

## Splitting the resonance to one quartet

Use the unit physical torus and add to the positive charged color's spatial covariant momentum a smooth static Abelian potential
$$
 \varepsilon(\cos(2\pi x_3),\ \sin(2\pi x_3),\ 0).
$$
Use minus the same potential on the opposite charge and zero on the neutral color; these are the adjoint links of the diagonal fundamental connection with half these angles. Sample by actual edge transports, keeping the thermal seam. Start with a sufficiently small fixed holonomy radius and then a nonzero $\varepsilon$ sufficiently small compared with that radius. On the sphere the flat singular gap is at least $c|\alpha|/N$; deforming to the helical connection changes $D$ by at most $C\varepsilon/N$, by the Wilson gap/resolvent identity and the maximum represented link displacement. Thus the boundary stays invertible throughout.

In the continuum the positive charged chiral block at the compensating time Fourier mode, up to an overall sign, is the spatial Hermitian Weyl operator minus $i\alpha_4$. The spatial operator is
$$
 \boldsymbol{\sigma}\cdot(-i\nabla+\boldsymbol{\alpha})+
 \varepsilon B,\qquad
 B=\sigma_1\cos(2\pi x_3)+\sigma_2\sin(2\pi x_3).
$$
Other time modes have nonzero imaginary scalar, and the neutral color has the thermal gap. The oppositely charged block has equal nullity by the real color and spin symmetry. It suffices to show that the spatial operator cannot have two independent zero modes. Let $P$ be the projection onto constant spatial spinors and $Q=1-P$. The restriction to $Q$ of $\boldsymbol{\sigma}\cdot(-i\nabla)$ has inverse of norm $1/(2\pi)$. At zero perturbation, $B$ maps the two constant spin states into the Fourier modes of momentum $+2\pi e_3$ with spin down and $-2\pi e_3$ with spin up respectively, both with eigenvalue $-2\pi$. Thus
$$
 P B Q[Q\boldsymbol{\sigma}\cdot(-i\nabla)Q]^{-1}Q B P=-P/(2\pi).
$$
Let $d=|\boldsymbol{\alpha}|+\varepsilon<\pi/2$. The perturbed inverse on $Q$ changes by at most $d/[2\pi(2\pi-d)]$. In the two-dimensional Schur complement at zero the first term is $\boldsymbol{\sigma}\cdot\boldsymbol{\alpha}$ since $PBP=0$. The second term is minus $\varepsilon^2$ times the displayed compression with the perturbed inverse. Its **half trace** is at least $\varepsilon^2[1/(2\pi)-d/(2\pi(2\pi-d))]>0$. The Schur matrix cannot vanish. The full spatial nullity is therefore at most one. For $\alpha_4=0$ its adjoint chiral block has the same nullity since the spatial operator is Hermitian; for $\alpha_4\ne0$ both are invertible. Across both charges the four-component Dirac nullity is at most four on the entire closed ball.

The fifth continuum singular value is consequently bounded below by a strictly positive constant on this compact ball. Continuity follows by bounded perturbation of the Dirac operator and singular-value min–max. The [fixed smooth connection singular-value limit](smooth_thermal_singular_values.md) transfers this lower bound to $2N\sigma_5(D)$ throughout the ball for all sufficiently large $N$. Uniformity here follows by a finite net: changing $\alpha$ by $\delta\alpha$ costs at most $C|\delta\alpha|/N$ in the lattice overlap norm by the same Wilson resolvent bound. No simultaneous limit over general gauge fields is used.

## An open set of transverse link coordinates

Throughout the preceding small deformations the eight-dimensional low cluster stays isolated. One can take spectral projections of the Hermitian matrix with off-diagonal blocks $D,D^*$ on a contour about zero of radius $c'/N$ strictly below the next free singular value. The perturbation in that matrix is at most $C(|\alpha|+\varepsilon)/N$. The resolvent identity bounds the change of its projection by $C'(|\alpha|+\varepsilon)$, uniformly in $N$. Its two diagonal projections are equal by normality and commute with chirality. Choose the radius and amplitude above small enough that each of the two chiral cluster frames is obtained by projection of its original frame followed by Gram orthonormalization. These frames continuously extend over the whole ball and deformation. Hence the boundary winding computed in the flat frame persists.

At the central flat point $Q_b$ is isometric on the eight null directions: each charged Fourier vector is covariantly constant in its cell, so every transported summand in the normalized cell average is the same. Along the small smooth family the change in $Q_b$ is bounded by $C(|\alpha|+\varepsilon)$: each monotone cell path has at most $4b$ links, each link change costs at most $C(|\alpha|+\varepsilon)/N$, and the normalized row estimate follows from Cauchy–Schwarz in each disjoint cell. The projection bound above then gives a fixed positive lower singular bound on the restriction of $Q_b$ to the entire low cluster. In particular every fine zero mode is detected. Accretivity gives $\ker(D+tQ_b^*Q_b)=\ker D\cap\ker Q_b$ for $t>0$, since $\operatorname{Re}D=D^*D$. Thus the physical $T_b$ is strictly positive, including at zeros of $p$, by its [actual Pfaffian formula](terminal_normalization_equivalence.md).

Fix any such finite $N$. In product link exponential coordinates about the helical central field the four holonomy coordinates are four independent linear directions (all base links and holonomy displacements are diagonal). Complete them by real transverse coordinates $y$. A tube about the compact ball can be parametrized, for example by multiplying the links of the helical family by exponentials of a complementary linear subspace. Its differential at zero in transverse directions and holonomy directions has full rank, uniformly along the ball, as seen in the right-translated link frames. Shrinking the tube gives a coordinate patch with Haar Jacobian bounded above and below by positive constants. All fields are strictly within the positive plaquette collar for large $N$; continuity preserves this in a smaller tube. Shrink again so the boundary gap, the separated cluster, the lower bound on $\sigma_5$, terminal detection and the winding persist for every $y$. Constants in this step may depend on $N$. The full index is zero by the path from the flat family and the Wilson gap.

For each fixed $y$ some interior $\alpha$ has $s=0$ by the winding, while the boundary has a common positive lower gap. Moreover $s$ is uniformly Lipschitz in the four $\alpha$ coordinates on this finite tube. At a point on a segment from such a zero to the boundary with $s=u/2$, the four-ball of radius $u/(8L)$, with $L$ a positive common Lipschitz bound, lies inside the coordinate ball for all small $u$. Indeed the uniformly positive boundary gap and Lipschitz bound keep its center a fixed distance from the boundary. This four-ball has $u/4<s<u$. The event is measurable and its slice volume is bounded below by $c_Nu^4$ independently of the chosen center, so Fubini needs no measurable selection of zeros.

On the event, $s<1$ occurs with at least fourfold multiplicity by the [physical overlap symmetries](spectral_mass.md). The uniform fifth gap leaves exactly four small singular values. The remaining factors in the positive Pfaffian product have upper and strictly positive lower bounds at fixed $N$. Thus $c_Ns^2\le p\le C_Ns^2$. The source density $T_b$ and gauge weight are bounded above and below by positive constants on the compact tube. Haar integration proves (1) and the density-ratio comparison. Taking disjoint shells with $u$ decreasing by a factor four gives a fixed positive contribution from each shell to each critical moment in (2). The original single source expectation on this patch is finite since multiplication by $p$ cancels its one inverse density. Uniform control of that first moment on the running sequence and the contribution of the charged sectors remain open.

Signed by OpenAI Codex.
