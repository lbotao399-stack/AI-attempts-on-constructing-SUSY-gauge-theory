# The signed thermal normalization at almost every prescribed terminal Wilson field

On the original thermal trajectory take $N=M3^j$, fixed terminal side $M\ge2$, $\beta=4\log N/K$ for fixed $K>0$, and any deterministic real $m_N\to0$. Set $u=|m_N|+1/\beta$ and $A_N=Nu(1+N^3u^{3/2})$. For the original normalized positive gauge transitions let $f_N(V)$ be the prescribed-terminal-link vacuum with terminal gluino integrated, divided by the original unconditioned signed $Z_{m_N}$. This is a density against product probability Haar on the $q=4M^4$ terminal links. There are $c_M,C>0$, depending also on fixed running parameters, such that at large $N$ and $1\le T\le A_N$,
$$
 \Pr_{\rm Haar}\{|f_N(V)|<e^{-T}\}
       \le C_M \exp[-c_M T\log N/A_N].                              \tag{1}
$$
For almost every single fixed terminal field $V$ at all sufficiently large $j$,
$$
 |f_N(V)|\ge\exp[-C_M A_N\log(2+j)/\log N].                           \tag{2}
$$
Moreover $f_N(V)\ne0$ for Haar-almost every $V$ simultaneously at every finite cutoff on this sequence where the physical transfer applies. In particular the whole conditional canonical source norm at radius $14/25$, now divided by its own actual signed integrated-gluino vacuum, is at most $\exp(C_M A_N)$ at almost every such $V$ for all large $j$. This includes the stipulated one-loop mass with any fixed second-order displacement and all source degrees. At $|m_N|\le B/\beta$ one has $A_N\le C_B N^4/\beta^{5/2}$. The proof controls the modulus; a positive sign on all terminal gauge fields and a cutoff-independent estimate at the pole are separate conditions.

**Analytic approximation of the original terminal density.** Each last-step kernel is $\exp(\beta\langle V_e,M_e\rangle)/\int\exp(\beta\langle V'_e,M_e\rangle)dV'_e$, with $|M_e|\le1$ the original averaged quaternion and the real quaternion pairing of the [actual gauge block](critical_mass_physical_eom_contact_lift.md). Its normalizer is at least one by Haar symmetry and Jensen. All earlier gauge kernels are positive probability kernels. Before the last step the total variation of the signed history divided by $Z_m$ is at most $e^{C A_N}$ by the [thermal spatial estimate](critical_mass_canonical_spatial_pressure.md), already at degree zero. Consequently replacing the product numerator by the degree-$D$ Taylor polynomial of the exponential of the sum gives a polynomial $P_D$ in the Cartesian quaternion coordinates with
$$
  \sup_V|P_D(V)-f_N(V)|
       \le e^{C A_N+q\beta}\frac{(q\beta)^{D+1}}{(D+1)!} .
$$
Take $D=\lceil C' A_N/\log N\rceil$ with a sufficiently large fixed $C'$. In fact $A_N\ge N^4\beta^{-5/2}$, $\beta$ is a fixed multiple of $\log N$, and $\log((D+1)/(e q\beta))\ge2\log N$ eventually. The error is then at most $e^{-2 A_N}$. The exact integral of $f_N$ is one, since the terminal gluino was integrated and every gauge kernel integrates to one. Hence $\sup_V|P_D(V)|\ge1-e^{-2A_N}$.

**Product Remez estimate.** Parametrize each unit quaternion by the usual three spherical angles with domains $[0,\pi],[0,\pi],[0,2\pi]$. The probability Haar density relative to the normalized product of these angle lengths is bounded by an absolute constant. Polynomial restrictions have trigonometric degree at most $D$ in each of $3q$ angle variables. On any one angle interval a trigonometric polynomial $P$ of degree at most $D$ obeys
$$
 \sup |P|\le (C/\delta)^{2D}\sup_E |P|
$$
on a measurable subset $E$ of relative length $\delta>0$ (increasing the absolute $C$). To see this, split a full circle into two semicircles if necessary and use the half containing the larger portion of $E$. Pick $2D+1$ interior density points in successive alternate equal-measure bins of $E$, with neighboring points spaced at least $c\delta/(2D+1)$. Chord distance at angular distance at most $\pi$ is at least twice that distance divided by $\pi$. Apply Lagrange interpolation to $e^{iD\theta}P(\theta)$ on the unit circle. In its $k$th denominator the products of the gaps contribute $k!(2D-k)![c\delta/(2D+1)]^{2D}$, and its numerator is at most $2^{2D}$. Summation and the factorial bound prove the inequality. Values on null sets can be dropped.

On a product of $d$ such intervals, if a set has relative measure $\delta$, its base points with last-coordinate fiber length at least $\delta/2$ have relative measure at least $\delta/2$. Apply the one-variable bound on those fibers, then the induction hypothesis to this same base set for every last coordinate. One obtains $(C_d/\delta)^{2dD}$ in the product inequality. Passing from Haar probability to normalized angle lengths costs only a constant depending on $q$. Use this bound on $P_D$ and the sublevel set in (1), on which $|P_D|\le2e^{-T}$. The supremum lower bound proves (1), after adjusting constants. Also $f_N$ is real analytic in the terminal variables by the bounded exponential mixture. A nonzero real analytic function on this connected compact group has a Haar-null zero set.

Take $T=C''_M A_N\log(2+j)/\log N$ in (1), with $C''_M$ large enough that the probabilities are summable. Borel–Cantelli proves (2) without an independence hypothesis. At a prescribed field the entire undivided mixed source numerator divided by $Z_m$ costs at most $\exp(C A_N+8\beta M^4)$ as proved by the [spatial lift](critical_mass_canonical_spatial_pressure.md). Its bound retains a factor $C\|v\|_2/\sqrt u$ per additional physical row $v$, and it also bounds the coefficients at the physical finite-rank pin with the recorded pin factor. Division by (2) proves the conditional result in the stated integrated-gluino normalization. Dividing instead by the scalar at the physical pin would require a lower bound on that scalar.
