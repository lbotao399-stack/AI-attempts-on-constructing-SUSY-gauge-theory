# Two neutral sewn indices at a surface cost in the massless top law

Issue #305, adjoint overlap C14. Li Botao, operator. OpenAI Codex, calculation. On the running trajectory of the [two-cut gauge estimate](sewn_gauge_surface_probability.md), take two independent histories $U,V$ with the original massless terminal density, and the matching kernel $H$ of the [paired source calculation](matched_terminal_history_pairs.md). Write $W_1(U,V),W_2(U,V)$ for the [two sewn fields](two_copy_source_sewing.md) and $\nu$ for the fine overlap index. For every fixed terminal tolerance $0<\eta\le\pi$ and sufficiently large fine lattice side $N$, there is an event with
$$
 \mathbb E[H\,\mathbf1_{\rm event}]\ \ge\ \exp[-C_\eta N^3\log N].
 \tag{1}
$$
On it, both outputs are admitted, the paired log gauge discrepancy is at most $C/N^2$, and
$$
 \nu(U)=\nu(V),\qquad \nu(W_1(U,V))=\nu(W_2(U,V))=0 .
 \tag{2}
$$
The same statement holds for the ordinary vacuum law. The index-zero conclusion controls the topologically forced part of the massless kernel. The sizes of the singular values in the neutral sector still enter the ordinary vacuum.

### An exact index identity on common spatial boundary links

First use a common array of spatial links on the two cut slices for all fields under comparison. Take any two admitted fields with this array. In the direct sum of their unitary shifts, right-multiply each forward temporal link *arriving* at $N/2$ by a uniform real two-copy rotation through angle $\theta$, and each one arriving at $0$ by its inverse. Use the adjoints on the reversed edges. The thermal seam is scalar on copies. In a crossing plaquette the two rotations flank only the spatial transport on the arriving slice. They cancel there, since its two color blocks are identical. Each plaquette therefore has its original operator-norm cap, also at intermediate angles. The November [unitary-shift Wilson gap](gauge_weight.md) gives $H_{\rm W}^2\ge 1/2$ on this whole auxiliary space, where $H_{\rm W}$ is its Hermitian Wilson matrix. Thus the trace of its sign, and hence the sum of the fine indices at the physical endpoints, stays fixed. At $\theta=\pi/2$ change the constant copy frame on the second half by the inverse crossing rotation. Both interfaces become diagonal again and on that half the two color blocks have exchanged places. Right multiplication at arrival keeps each temporal color transport assigned to its original positive initial site. This proves invariance of the **sum** of indices upon exchanging halves of any two such fields. Either choice of which half to exchange gives the same sum, by a global permutation of copies.

Let $R$ be a reference history with these common spatial boundary links. Reflection reverses the fine index by (14) of the [Wilson reflection identity](sources20_temporal_forms.md), including the thermal seam. The field $W_1(R,R)$ is its own reflection and has index zero. With common boundary links the reflection of $W_1(V,R)$ is $W_1(R,V)$: the spatial links on the two fixed slices agree, and reflection interchanges the two sets of positively based temporal bonds with inversion. Exchange the second halves of $W_1(U,R)$ and $W_1(R,V)$. The outputs are $W_1(U,V)$ and $W_1(R,R)$. Thus
$$
 \nu(W_1(U,V))=\nu(W_1(U,R))-\nu(W_1(V,R)).
 \tag{3}
$$
Applying the same rotation to $U$ and the reflection of $V$ gives
$$
 \nu(W_1(U,V))+\nu(W_2(U,V))=\nu(U)-\nu(V).
 \tag{4}
$$
All exchanged fields with common cut links have positive gauge weight whenever the inputs do: their crossing faces equal original ones up to orientation and conjugation.

### Returning to the original independent measures

Keep the full margin event of the [two-cut estimate](sewn_gauge_surface_probability.md), of one-history mass at least $1-e^{-cN^5}$. Partition $SU(2)$ into at most $C\delta^{-3}$ measurable cells of angular diameter at most $\delta=N^{-15}$, using closest centers from a maximal $\delta/2$-separated set (break ties by center order). Disjoint balls of radius $\delta/4$ give the count by their Haar volumes. Use the product partition on the $6N^3$ raw spatial boundary links, so the number of cells is at most $(C\delta^{-3})^{6N^3}$. In each occupied product cell fix a single history $R$ from its margin event. To compute integer labels only, move the cut spatial links of each history in that cell along their short geodesics to the array of $R$. Each face moves by at most $4\delta$, and each sewn face throughout this deformation lies within $5\delta$ of an original face since at most one arriving spatial link was exchanged. The initial angular slack is $N^{-5}$. All relevant fields stay admitted. Equations (3) and (4) therefore apply to their original indices, including the index of $W_1(U,R)$. No link is fixed in the Haar integrations.

Subdivide each cell by the input index and the integer $\nu(W_1(U,R))$. At positive terminal density the first takes at most $J$ values by the [finite-rank source bound](matched_terminal_history_pairs.md). The other lies in $[-12N^4,12N^4]$ since the fine spin-color space has dimension $12N^4$ and its index is the chiral kernel imbalance. For the ordinary vacuum one input label suffices. Two histories in the same resulting class obey (2) by (3) and (4). Their boundary links differ by at most $\delta$ in every coordinate, hence the absolute log gauge discrepancy is at most $C/N^2$ by the original two-cut estimate.

Within each class of one-history probability $p$, the terminal Haar-intersection inequality gives an unnormalized joint expectation of $H$ at least $v^d p^2$, where $v=(\eta-\sin\eta)/(2\pi)$ and $d=3\cdot32^4+1$. It holds for arbitrary correlations of the readings with the two index labels. Summing these bounds and applying Cauchy–Schwarz to the class probabilities proves
$$
 \mathbb E[H\,\mathbf1_{\rm event}]
 \ge \frac{v^d(1-e^{-cN^5})^2}{J(24N^4+1)(C\delta^{-3})^{6N^3}},
$$
which gives (1). The event can be taken to be membership in the same class on both inputs. Normalization by $\mathbb E H\le1$ preserves the lower bound. Neither the event probability nor index zero gives a cutoff-independent lower bound on the massless Pfaffian product. The required integrated comparison in C14 remains open.
