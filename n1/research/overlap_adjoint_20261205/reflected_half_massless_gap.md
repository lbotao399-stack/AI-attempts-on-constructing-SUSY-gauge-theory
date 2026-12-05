# A massless overlap gap on lattice reflection doubles

Issue #305, adjoint overlap C14. Li Botao, operator. OpenAI Codex, calculation. Use the actual negative Wilson height and half overlap of the [November chiral construction](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L36-L51), with the physical thermal seam. Form either [self-sewn history](two_copy_source_sewing.md) by doubling one half of an admitted original field with its temporal reflection about the sites $0,N/2$. Both cut slices have their original spatial links. On a slice at time $t$, let $B_t$ be the sum of the three spatial Wilson Laplacians. If $b=\min(1,\min_t\lambda_{\min}(B_t))>0$, the smallest singular value of the complete massless overlap $D$ on this double obeys
$$
 s_{\min}(D)\ \ge\ \frac{c b}{N[C N^8(1+b^{-1})]^{2N}}.                 \tag{1}
$$
Here $c,C>0$ are absolute. At every finite cutoff $b>0$ almost surely under the unrestricted original massless top law for either double. The self-sewn massless vacuum is therefore strictly positive for almost every input, including on each charged sector of positive top mass. The estimate is on the doubled original half, without a smoothness or continuum-gap assumption.

### The sign of the Wilson matrix as a half-line evolution

On the double, the second half of every temporal transport runs back along the first. The temporal holonomy at each spatial site is identity, so temporal parallel transport gives periodic color frames in which all temporal links are identity and the spatial shifts at $t$ and $-t$ agree. Lift the spinors to integer times with $f_{t+N}=-f_t$. In the [source stencil](source_transfer.md), $D_W=-1+\sum_{\mu\ {\rm lattice\ directions}}(\mathrm{lap}_\mu+\gamma_\mu\mathrm{diff}_\mu)$ and $H=\mathrm{chir}\,D_W$. Here $\mathrm{lap}_\mu=1-(T_\mu+T_\mu^*)/2$, $\mathrm{diff}_\mu=(T_\mu-T_\mu^*)/2$ for the forward unitary shift $T_\mu$. With $P_\pm=(1\pm\gamma_4)/2$, the Wilson diagonal in time is $B_t+C_t$, where $C_t$ is the sum of the three spatial $\gamma_i\mathrm{diff}_i$. The on-site $+1$ from the temporal Laplacian cancels the Wilson height $-1$ exactly. $B_t$ commutes with $\gamma_4$ and is positive, while $C_t$ is skew-adjoint and anticommutes with $\gamma_4$.

The two operators $D^*D$ and $\mathrm{chir}$ commute by $D=(1+\mathrm{chir}\,\mathrm{sgn}H)/2$. Take a normalized unit singular vector $v$ for the least singular value $\epsilon$, of chirality $q\in\{1,-1\}$. Its projection on $qH>0$ has norm $\epsilon$, by this same formula. On the auxiliary real half-line $s\ge0$ set
$$
 f(s)=e^{s qH}\mathbf1_{qH<0}v .
$$
The Wilson gap gives exponential decay. At $s=0$, $\|f(0)\|^2=1-\epsilon^2$, and its component of chirality $-q$ has norm at most $\epsilon$. Using $\partial_s f=qHf$, the time slices satisfy
$$
 K_t f_t=P_- f_{t+1}+P_+ f_{t-1},
 \qquad K_t=B_t+C_t-q\,\mathrm{chir}\,\partial_s .                    \tag{2}
$$
Pairings in the next calculation integrate the spatial spin-color inner product over $s\ge0$, with complex conjugation on the first factor.

### Boundary flux at the two fixed slices

Set $g_t=\gamma_4 f_{-t}$. It satisfies the formal adjoint of (2) on the open half-line: $B_t$ is even under reflection, $C_t$ changes sign on conjugation by $\gamma_4$, and $\mathrm{chir}$ anticommutes with $\gamma_4$. Define the bond pairing
$$
 J_t=\langle g_{t+1},P_+ f_t\rangle-\langle g_t,P_- f_{t+1}\rangle .
$$
Subtract (2) paired against $g_t$ from its formal adjoint paired against $f_t$. Integration by parts in $s$ gives
$$
 |J_t-J_{t-1}|=|\langle g_t(0),\mathrm{chir}\,f_t(0)\rangle_{\rm space}|.
$$
Summing the absolute values over one period costs at most $2\epsilon$: $\gamma_4$ interchanges the two chiralities, and the two cross terms are bounded by Cauchy–Schwarz in space and time, using $\|f(0)\|\le1$. At $t=0$, the real part of the bond pairing is $\operatorname{Re}\langle f_0,P_+ f_{-1}+P_- f_1\rangle=\operatorname{Re}\langle f_0,K_0 f_0\rangle$. At $t=N/2$, antiperiodicity gives the **negative** of the corresponding real part at that slice. For either slice one has
$$
 \operatorname{Re}\langle f_t,K_t f_t\rangle
 =\langle f_t,B_t f_t\rangle+
     \tfrac q2\langle f_t(0),\mathrm{chir}\,f_t(0)\rangle_{\rm space}.
$$
Adding the two boundary forms and discarding their positive endpoint components yields $b\|f_0\|^2\le 2\epsilon+\epsilon^2/2\le3\epsilon$. The subscript $0$ here indicates time zero and the norm still integrates over the half-line.

### Propagation to all time slices

All scalar coordinates of $f(s)$ belong to the same subspace of $L^2(0,\infty)$ spanned by at most $12N^4$ distinct functions $e^{-\lambda s}$ with $0<\lambda\le13$, by the [full Wilson gap and norm bound](gauge_weight.md). On this space $-\partial_s$ has norm at most $26\cdot12N^4$. Indeed its Hermitian part is positive by integration by parts. In an orthonormal Schur basis its triangular diagonal consists of the real rates $\lambda$. Positivity bounds each off-diagonal entry of its Hermitian part by the geometric mean of the two diagonal entries. Each strict triangular entry of the full derivative is twice that entry. The Frobenius bound gives the claim. Consequently every $K_t$ and $C_t-q\,\mathrm{chir}\,\partial_s$ has norm at most $C N^4$ on these slice functions, also after a constant spin projection.

Project (2) by $P_-$ at $t$, then by $P_+$ at $t+1$. Since $C_t-q\,\mathrm{chir}\,\partial_s$ interchanges the two temporal spin projections,
$$
 \begin{aligned}
 \|P_- f_{t+1}\|&\le C N^4\|f_t\|,\\
 b\|P_+ f_{t+1}\|&\le\|f_t\|+C N^4\|P_-f_{t+1}\| .
 \end{aligned}
$$
Iteration gives $\|f\|^2\le N[C N^8(1+b^{-1})]^{2N}\|f_0\|^2$. The spectral expansion in $s$ gives $\|f\|^2\ge(1-\epsilon^2)/26$. For $\epsilon\le1/2$ these inequalities give (1); increasing $C$ gives it for the remaining values as well.

### Positive massless weight from every positive-mass subset of the input law

The quadratic form of $B_t$ is half the sum of the three squared spatial covariant differences. A null vector is covariantly constant on that slice, so its value at a root is fixed by every based spatial holonomy. A spanning tree leaves at least two independent fundamental link variables. Conditional on the tree under product Haar measure, the corresponding based cycles are independent Haar matrices. Almost surely their adjoint rotations have distinct axes and their common fixed vector space is zero. Spin is a spectator. The finitely many slices hence all have $B_t>0$ outside a Haar null set, also under every density of the original model. The same property holds on both self doubles. By the [massless orientation](measure_and_chiral.md), (1) makes their Pfaffians strictly positive.

Fix $N$. Let $S$ be any measurable set of positive probability in the massless top law. Almost every $U$ in $S$ has $T_B(U)w_\beta(U)>0$ and both massless self-sewn vacuum weights positive. In a neighborhood of $(U,U)$ the two independent histories still have identical indices, both sewn vacuum densities are strictly positive, and the terminal kernel $H$ is positive: the ball intersections at coincident readings include a smaller open ball, also for independent root rotations in a neighborhood of the identity. All these inequalities persist by continuity on the open admitted set. Choose $U$ also in the support of the input law restricted to $S$. A product of two sufficiently small copies of the same neighborhood has positive restricted pair probability. Thus the integral over $S\times S$ of the terminal kernel times the minimum of the original paired top density and the original paired sewn vacuum density is strictly positive. Its value need not have a cutoff-independent lower bound. The event of two zero indices at [surface probability](sewn_zero_index_surface.md) need not itself satisfy (1).
