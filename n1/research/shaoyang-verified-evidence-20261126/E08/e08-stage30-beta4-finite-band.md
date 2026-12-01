# E08: certified nonzero filtered rank for one actual finite Wilson transfer

This supplies an explicit, rigorously nonempty transfer band with two independent source transitions on the actual $3^3$ spatial, $N_t=4$ Wilson–Majorana torus, bare mass $m=0$, $\beta=4$, antiperiodic fermions in time, and the same physical Gauss projection as the source-mapped E08 work. The band floor is extremely small; this is **not** meaningful low-energy progress, neither a physical mass-gap estimate nor an E08 acceptance item. The bound requires no Galerkin diagonalization.

## Keep the actual witness; control the projected error

Take the three normalized gauge-invariant physical probes $\Omega,w,u$ and two actual fixed-spin source slabs $D_A,D_T$ from the independently verified [complementary transfer rank](./e08-stage30-saturated-finite-rank.md). The triangular witness is the two rows $\langle w,D_i\Omega\rangle,\ \langle w,D_i u\rangle$ in the two columns $i=A,T$. Write $K$ for the actual normalized gauge convolution, $T=K^{1/2}vM_0K^{1/2}$, $\Lambda\ge\|T\|$, $a>0$ with $T\succeq aK$, and $k_*>0$ a lower bound for the finite harmonic support of all three probes. Use the original positive $T$ obtained from the ordinary thermal trace, not the pointwise Pfaffian or a modified field law.

By positive-form order, for any probe $\psi$,
$$
\|T^{-1/2}\psi\|^2\le a^{-1}\|K^{-1/2}\psi\|^2\le (a k_*)^{-1}.
$$
This follows from $(T+\epsilon I)^{-1}\preceq(aK+\epsilon I)^{-1}$ and monotone convergence; inverses here are only quadratic forms on the stated finite-harmonic input. With $P=1_{[x\Lambda,\Lambda]}(T)$ this yields
$$
\|(1-P)\psi\|\le\sqrt{x\Lambda/(ak_*)}.
$$
If $C\ge \max_i\|D_i\|$, replacing both endpoints by their projections perturbs each entry by at most $2C\sqrt{x\Lambda/(ak_*)}$, hence the two-by-two matrix by at most $4C\sqrt{x\Lambda/(ak_*)}$ in operator norm. No normalization of the projected vectors is needed. A nonzero determinant of this projected matrix proves rank of the *compressed* source pair; spectral weights are strictly positive on $\operatorname{ran}P$ so the same-band reflected Gram has rank two with its original partition $Z=\operatorname{Tr}T^4$.

## Actual numerical constants (conservative dyadic choices)

All operators below use the fixed canonical fermion coordinates of the [independent transfer audit](./e08-saturated-finite-rank-independent-audit.md). Use the conventional relative-positive spatial Wilson multiplier, with coefficients $\alpha_p\le\beta=4$ across 81 spatial plaquettes, hence $v\ge e^{-648}>2^{-1296}$. Changing $v$ by a common positive scalar rescales $\Lambda$, $a$ and $D_i$ together and does not change the relative certificate.

* The canonical spatial Gaussian has $d=162$ coherent modes, $I\preceq B\preceq7I$ at $m=0$, and pair matrices obtained from orthonormal temporal-polarization restrictions of the original spatial Majorana skew stencil, so their norms are at most $4+6<11$. This follows directly by the six norm-one directed spin/adjoint spatial hops and the norm-four diagonal; the orthonormal canonical spin change has norm one. A pair generator $\frac12\sum_{ij}A_{ij}c_i c_j$ for a skew $A$ has norm at most $(d/2)\|A\|$ by unitary skew-block reduction to at most $d/2$ independent creation or annihilation pairs, each of norm one. The same bound holds for the adjoint pair exponential. The canonical congruence of the hole exterior powers of $B$ therefore gives $e^{-1782}I\preceq M_0\preceq e^{1782}7^{162}I$. Using $e<4$ and $7<8$, take $a=2^{-5000}$ and $\Lambda=2^{4096}$.
* Each fixed ordered coherent source monomial is obtained by placing bounded canonical creation/annihilation operators to the exterior sides of the unmarked Gaussian in the exact Berezin kernel. This is the coherent occupation-monomial multiplication rule, with norm at most $\|M_0\|$ per monomial because each individual Fock operator has norm one. Bound the scalar coefficient sum of $A_3$ by $6\cdot2\cdot4\cdot3\cdot4=576$ from plane, derivative sign, clover word, color and coherent spin; its individual curvature spin coefficients are bounded by one. Bound that of $O_T$ by $6\cdot4^3=384$ from distinct color tuples and three coherent spin indices, using unit-norm Clifford and Darboux matrices. Both sums are $<2^{10}$, so $C=2^{4106}$ bounds both exact slabs, since $v\le1$, $\|K\|=1$.
* The actual gauge spin eigenvalue $k_j$ is $I_{2j+1}(4)/I_1(4)$. On the required spin values $j=0,1/2,1,3/2$, the first numerator-series term is at least $2/3$, and $I_1(4)\le e^4<2^8$, so $k_j>2^{-9}$. The probes have at most 5 nonconstant links per harmonic term, including when the adjoint transporter shares a clover link, so $k_*=2^{-45}$ works.

Let $H$ be the exact curvature vector of the saturated source test. Write $A=\|K^{-1/2}H\|$, $I_v=\int_{\rm Haar}v\|H\|^2$, and recall $\|H\|^2\ge3/512>2^{-8}$ and $|c_T|=2\sqrt2>1$. The two nonzero triangular diagonal entries are $I_v/A,c_T I_v/A^2$, so
$$
|\det W|=|c_T|I_v^2/A^3
  \ge |c_T|v_{\min}^2 \|H\| k_*^{3/2} > 2^{-2664}.
$$
The two-by-two norm $\|W\|\le2C$ gives $\sigma_{\min}(W)>2^{-6771}$. Inserting the specified constants at $x=2^{-32000}$ gives
$$
4C\sqrt{x\Lambda/(ak_*)}<2^{-6772}.
$$
Therefore the original reflected Gram of the two sources restricted to actual spectral eigenvalues $t\ge 2^{-27904}$ (normalization $v\le1$ and $\|K\|=1$ above) has rank two. With one unmarked step on each side, it is an actual fixed finite two-source $N_t=4$ test. If retaining a quantitative normalized lower Gram margin, the projected $W$ has $\sigma_{\min}\ge2^{-6772}$, the two $w$ probes have norm at most one, the two input probes span an operator of norm at most $\sqrt2$, and the source Hilbert–Schmidt mass on this band is bounded below by $\sigma_{\min}^2/2$ times the minimum two spectral factors divided by the original $Z$. This optional lower bound is even smaller and not evaluated here.

The [rational replay](./e08_beta4_band.py) checks the integer/dyadic inequalities and no empirical jitter or untrusted spectrum is needed. The practical next subproblem is still a **much tighter, physically specified** band $t/t_*\ge x_{\rm phys}$ and the same actual transfer-moment matrix with a validated margin. The present positive cutoff close to zero quantifies the continuity of finite-rank saturation, not the needed low-energy transition physics.
