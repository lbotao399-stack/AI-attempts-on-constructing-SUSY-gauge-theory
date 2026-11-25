# Full clover–gluino cofactors at each prescribed physical time

On the original cubic Wilson–Majorana lattice with $N$ time slices, take the adjoint Wilson operator $D_{m,s}$ at real seam $s$ and let $1_t$ be restriction to the spin–color space on slice $t$, with $1_t^*$ its isometric inclusion. For every real mass in a fixed compact subinterval of $(-1,\infty)$ there is a common $C>1$ such that, whenever $D_{m,s}$ is invertible, every distinct pair of slices with forward separation $r\in\{1,\ldots,N-1\}$ satisfies

$$
 s_{\min}(1_{J+r}D_{m,s}^{-1}1_J^*)\ge C^{-1-\max(r,N-r)} .       \tag{1}
$$

In particular this holds at $r=\lfloor\tau N\rfloor$ for any prescribed $0<\tau<1$, in every gauge field where the inverse exists. With $g^2=K/\log N$, $\beta=4/g^2$, choose either the original full six-plane mass row $\chi$ or the original complete three-spatial-plane magnetic row independently at each end. Denote their original undivided spin-block cofactor by $\mathcal C(y,x)$, including both $1/g$ factors and the barred spin matrix. For each fixed unit source spinor $h$, each $3\le r\le N-3$ and each fixed source site $x$ on slice $J$, there is a deterministic sink site $y$ on slice $J+r$ with

$$
 \frac{\int e^{-\beta E}\|\mathcal C(y,x)h\|\,dU}
      {\int e^{-\beta E}|P_{m,s}|\,dU}
 \ge c\,g^{-2}N^{-3-4p}e^{-24\beta} C^{-1-\max(r,N-r)},
 \qquad p=12+144/K .                                               \tag{2}
$$

Here $P_{m,s}$ is the oriented vacuum Pfaffian. For the physical thermal seam the same bound holds divided by the actual signed partition $Z_{m,s}>0$, since $Z_{m,s}\le\int e^{-\beta E}|P_{m,s}|\,dU$. The result uses the complete original row at each end at every prescribed mass covered by (1).

**Cauchy data.** Write $u_t$ for the restriction of the solution with source $v$ on $J$. Let $U_t$ transport the next slice back to $t$ along temporal links, including the seam. It is unitary and commutes with the temporal spin projections $P_\pm=(I\pm\gamma_0)/2$. Write $K_t$ for the on-slice block of $D_{m,s}$, so the equation on slice $t$ is

$$
 K_t u_t-P_-U_tu_{t+1}-P_+U_{t-1}^*u_{t-1}=\mathbf1_{t=J}v .       \tag{3}
$$

Each spin-diagonal block of $K_t$ is $B_t=I+m+W_{s,t}$ on its corresponding spin subspace. Here $W_{s,t}$ is the positive spatial Wilson half-Laplacian. The spatial Clifford differences interchange the two spin subspaces. Thus $\|B_t^{-1}\|\le(1+m)^{-1}$ and $\|K_t\|$ is bounded uniformly on the stated mass interval. Put $e_t=(P_+u_{t-1},P_-u_t)$, in the direct sum of the indicated slice spaces. At a homogeneous slice the plus projection of (3) determines $P_+u_t$ from $e_t$ by $B_t^{-1}$; the minus equation then gives $P_-u_{t+1}$ by unitary transport. Conversely, given $e_{t+1}$, solve the minus equation for $P_-u_t$ by $B_t^{-1}$, then the plus equation for $P_+u_{t-1}$ by unitary transport. Hence each direction costs a fixed factor $C$. At any homogeneous observation slice $t$ the two projections of (3) also directly give

$$
 \|e_t\|+\|e_{t+1}\|\le 2(1+\|K_t\|)\|u_t\| .                    \tag{4}
$$

From $t=J+r$, run the recurrence backwards from $e_t$ to $e_{J+1}$ through $r-1$ homogeneous transitions and forwards from $e_{t+1}$ to $e_J$ through $N-r-1$. At the source itself the two components of $u_J$ belong to $e_J,e_{J+1}$, and these same states contain both neighboring projections in (3). Thus $\|v\|\le(2+\|K_J\|)(\|e_J\|+\|e_{J+1}\|)$. Enlarging the same uniform constant proves (1) for each source $v$. The two slice spaces have equal dimension $12N^3$.

**A frame of individual fundamental leaves.** At any site select the forward-forward leaf of each of the three spatial clover planes $i<j$. Give it the private $j$-link based at $x+\hat i$. Among all twenty-four based leaves of the six-plane row at that site this link occurs only in its own selected leaf. Let $v_{ij}(x)$ be the imaginary color vector of the oriented selected fundamental plaquette, with the original fixed leaf coefficient absorbed. Condition on all links except the three private ones. Under interior product Haar measure the selected plaquette products are independent Haar quaternions. The coordinate of each imaginary vector in any unit color direction has bounded density. Gram–Schmidt on the three real colors, picking a unit normal to each preceding span, gives conditional failure probability at most $C\varepsilon$ for any successive distance below $\varepsilon$. On success their row matrix has determinant of modulus at least $\varepsilon^3$ and bounded norm, hence least singular value at least $c\varepsilon^3$. Every selected color has norm at least $\varepsilon$.

The three-link [bounded-degree Pfaffian comparison](critical_mass_physical_spectator_overlap.md) gives conditional failure cost $C e^{36\beta}\varepsilon$ relative to the original absolute vacuum. Choose $\varepsilon=N^{-p}$ as in (2). A union bound over $N^4$ sites gives a common successful event $G$ of absolute vacuum probability at least $1-CN^{-8}$. The conditions defining $G$ are invariant under every fundamental center-link flip: each selected plaquette's imaginary color merely acquires an overall sign.

**Retaining both coherent sums.** Let $L_{ij}(x)$ be the single selected leaf row $g^{-1}\gamma_i\gamma_j v_{ij}(x)\cdot u(x)$, where the dot is the supplied invariant color metric. At a sink slice, stacking the three plane outputs over all spatial sites gives a square matrix with minimum singular value at least $c g^{-1}\varepsilon^3$ on $G$, since each spin blade is unitary. At the fixed source $x$ use only one fixed selected spatial plane $q$, for instance $12$. Its transposed row applied to $h$ and multiplied by the original charge matrix $C_{\rm ch}^{-1}$ has norm at least $c g^{-1}\varepsilon$; the barred convention only changes external unitary spin factors. Applying (1), then the sink stack, gives on $G$

$$
 \sum_{\substack{y\in J+r,\ i<j\ \mathrm{spatial}\\\mathrm{sink\ sites\ and\ planes}}}
 \|P_{m,s} L_{ij}(y) D_{m,s}^{-1} C_{\rm ch}^{-1} L_q(x)^T h\|
 \ge c |P_{m,s}| g^{-2}\varepsilon^4 C^{-1-\max(r,N-r)} .           \tag{5}
$$

The sum dominates the Hilbert direct-sum norm. At a singular configuration use the undivided polynomial cofactor on the left. The right side then vanishes.

For a fixed $(y,ij)$ independently flip the private link of that leaf and the private link of $q$ at $x$ by center signs $\sigma,\sigma'\in\{1,-1\}$. The two patches are disjoint for the stated $r$. Adjoint parallel transport, $D$, $P$, and the undivided bare cofactor are exactly unchanged. Each complete row as a function of its own sign is the sum of a fixed row and its selected leaf multiplied by that sign. This is true for both the six-plane and the three-plane coherently summed rows. The mean of $\sigma\sigma'\mathcal C(y,x)$ over the four signs is therefore exactly the original two-leaf cofactor of (5), including at exact zeros. Both flips together affect at most twelve plaquettes, each with action defect in $[0,2]$. Haar invariance, invariance of $G$, the triangle inequality and the weight ratio $e^{24\beta}$ give

$$
 \int_G e^{-\beta E}\|\mathcal C_{ij,q}^{\rm leaf}(y,x)h\|\,dU
 \le e^{24\beta}\int_G e^{-\beta E}\|\mathcal C(y,x)h\|\,dU .      \tag{6}
$$

Summing (6) in (5) and dividing by $3N^3$ proves (2). In particular the loss in the logarithm of this absolute physical-time signal is at most $O(N+\log N)$ on the unrestricted thermal sea.

**Matched fields.** Include $G$ before the mesh selection of [the matched first approach](critical_mass_matched_first_approach.md). Its mass-zero failure cost is $O(N^{-8})$. Intersect $G$ with the all-seam positive orientation and twisted singular-value bounds defining the selected mesh event. This full event is invariant under every center-link flip, so (5)–(6) also apply to its integral alone. The same lower as (2), relative to the event's own vacuum, holds there; relative to the unrestricted signed partition it is multiplied by the event's positive fraction, at least $e^{-o(N^4)}/(2+N\delta)$ on the fifteen seams in the matched theorem. The spatial displacement in (2) can depend on the row pair, mass, mask, source spin and prescribed time. Removing the norm in the original spin correlation or fixing its spatial momentum requires control of cancellations.
