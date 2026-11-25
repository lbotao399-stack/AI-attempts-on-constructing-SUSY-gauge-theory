# Independent review and sharp rate for every individual integer charge

Reviewed and signed by OpenAI Codex for Li Botao, 2026-11-24. I checked [the native temporal slab construction](stacked_flux_physical_rate.md). The temporal gauge on one cylinder uses a smooth spatial $SU(2)$ frame, which exists on the three-torus by $\pi_0(SU(2))=\pi_1(SU(2))=\pi_2(SU(2))=0$. The outgoing spatial form is carried to the incoming one by the clutching map; changing the boundary identification by this map is essential to the collar construction. Its value at the base spatial root is the identity since the Landau representative has trivial time holonomy at that root. Both collars have a product frame, zero temporal potential and exactly the same spatial form at their respective active ends in the reference boundary frames. Transgression then cancels their two Chern integrals, while joining $k$ active cylinders retains $\pm 2k$ per base spatial period. The spatial period cover multiplies this by $n^3$, where $n=N/B_0$. The relevant spatial circles lie on integer temporal boundaries and have identity transport in the reference frames. The temporal edge holonomies at the spatial roots are also identity on every segment, including both collars. Thus sampling gives the required terminal identity exactly. The bounded-stencil spectral-projector comparison retains the bundle on all spatial and temporal copies at fixed sufficiently fine base sampling.

The original exponentially summable kernels compare a cell at distance $R$ from the two fixed-width collars with its periodic active or flat counterpart at cost $Ce^{-cR}$ in action density: bounded local stencils agree, and a path leaving the matching ball has length at least $R-C$. The resulting volume loss is $C_{B_0}N^3$. On the independent Haar fiber balls the linear Taylor term around even a nonstationary stack integrates to zero by inversion symmetry. The absolute row-sum Hessian bound gives $CVg^2$ for the remaining mean action error. Jensen therefore bounds the true gauge exponential from below with the cited constants. This proves the two one-sided sharp rates under their stated hypotheses.

**Exact microcanonical version.** Choose the fixed triadic $B_0$ sufficiently large also for the following single smooth test. In the interior of a unit continuum four-cube take a charge-one instanton in a small ball. In its singular outer frame multiply its potential by a smooth radial cutoff equal to one at the inner end of an annulus and zero at the outer end. Glue the regular inner frame by the original degree-one clutching map. The resulting smooth fundamental bundle and connection have charge one, and are flat in a specified trivial frame on a collar of the cube boundary. The opposite orientation gives charge minus one. This is the [original compact instanton gluing](../../../../charge_one_background.md), with the trivial exterior connection. Fix this template once. No smallness of its action error per copy is needed.

For every integer sequence $q_N\ne0$ satisfying
$$
 \frac{|q_N|}{Vg^2}\longrightarrow\infty,\qquad
 \limsup_{N\to\infty}\frac{|q_N|}{V}<\frac2{B_0^4},
$$
and all $b$ divisible by $B_0$ and dividing $N$, the massless complete $F=B,t=2$ source on the exact terminal identity fiber satisfies
$$
 \lim_{N\to\infty}\frac{g^2}{|q_N|}
            \log\mathcal E_N(\{q_N\})=-8\pi^2 .
$$
The same $B_0$ works for both native actions, either sign and fixed or varying terminal depth. To see this put $k=\lfloor |q_N|/(2n^3)\rfloor$ and $r=|q_N|-2kn^3$. Form the slab with charge $\operatorname{sgn}(q_N)2kn^3$. Its flat portion has at least $\delta n$ full unit time periods once collar neighborhoods are excluded, with some $\delta>0$ by the strict upper density condition. It thus contains at least $\delta n^4$ full spatial-temporal cells, exceeding $r<2n^3$ for large $N$. Put one copy of the corresponding oriented smooth test in each of $r$ separate flat cells. Choose lattice vertex frames identical to the previous stack outside the test interiors. The sampled modification leaves every length-$B_0$ terminal edge path untouched, since the test is trivial near all cube faces. Uniform fine admissibility and the same bundle isometry hold on all cells by the finitely many smooth local models and the fixed sufficiently fine base spacing. Integrating the Chern forms, or gluing their clutching maps, gives **exactly** $q_N$.

Each test modifies links in a bounded fine set of size at most $C_{B_0}$. For a fine cell $x$, put $d_i(x)$ equal to its distance to the $i$th changed set. Its action density differs from that of the unmodified stack by at most $C\sum_{i=1}^r e^{-c d_i(x)}$. Indeed before leaving the ball of radius $\min_i d_i(x)-C_0$ the original reconstruction and paths agree, and the remaining path-kernel tails are bounded as in the interface comparison; on the modified support both densities have a common uniform bound. The sum upper bounds the exponential of the minimum distance. Summing over the periodic lattice costs at most $C_{B_0}r$, including when the test boundaries abut. The case $r=0$ needs no comparison. Consequently
$$
 8\pi^2 |q_N|\le S_g(U_{q_N})\le8\pi^2 |q_N|+C_{B_0}N^3 .
$$
The same symmetric Haar-ball lower estimate and the positive lift $\mathcal W(L)$ now give
$$
 \mathcal E_N(\{q_N\})\ge g^{12}
 \exp[-(8\pi^2|q_N|+C_{B_0}N^3)/g^2-CV].
$$
Since $N^3/(Vg^2)=(\log N)/(KN)$ and $Vg^2/|q_N|\to0$, the error disappears at the claimed scale. The absolute-tail upper bound from the [original conditioned rate theorem](hidden_flux_physical_log_rate.md) supplies the reverse inequality. This includes odd charges and sequences alternating between positive and negative charge.
