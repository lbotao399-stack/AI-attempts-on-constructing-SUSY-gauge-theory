# Physical energy and mismatch density after two compact blocks

Use the [positive two-step history](physical_edge_tail.md) at $m\ge0$, zero final Majorana field and zero original sources, integrating all final gauge links. Let $V,V_1=V/81,V_2=V/6561$ count sites on the fine, first and final lattices. The expectation below contains the actual two-step Pfaffian and every normalized gauge kernel. With $\beta>0$ write the fine gauge Boltzmann factor as $e^{-\beta E}$, where
$$
 E=\sum_p(1-\operatorname{tr}_{\bf2}U_p/2)=\tfrac12\sum_p\|1-U_p\|^2.
$$
Keep the first gauge kernel stiffness $t>0$ fixed when comparing different values of $\beta$ in this proof.

## Volume-uniform entropy estimate

Put $r=\min(1/10000,\beta^{-1/2})$, $a=1/64$, $\Lambda=209952$. Denote the normalized Haar measure of the fundamental chord ball about identity by
$$
 H(r)=\frac2\pi\int_0^r x^2\sqrt{1-x^2/4}\,dx .
$$
Restrict each of the $4V$ positive fine links to this ball. It costs $H(r)^{4V}$ and gives $E\le48Vr^2$ since each four-link plaquette has chord at most $4r$. At each first edge every one of its paths has length at most 19, and its ordered straight triple has length three. Their pairwise chord difference from that triple is at most $22r$. The quaternion mean therefore has norm at least $1-22r$ and its unit polar part differs from the triple by at most $44r$.

Restrict the first coarse link to the chord ball of radius $a$ about this polar part. The normalized positive incoming kernel assigns probability at least $H(a)$ to it, for every $t\ge0$: its radial density relative to Haar decreases with radius, hence its conditional average on a centered ball is at least its full-group average. The normalized incoming kernels factor before the Pfaffian is inserted. All $4V_1$ restrictions therefore cost at most a factor $H(a)^{-4V_1}$ in a lower bound. On this trial set every adjoint interface mismatch is at most $2(a+44r)<1/16$. The [gap estimate](cross_scale_gap.md) gives a singular-value lower bound $m+1/(4\Lambda)$ for the compressed fine matrix. Its operator norm on all histories is at most $m+33/4$: each bracket of the two orthogonal spin-projected covariant shifts in $D_W$ is unitary, and the row lift has norm $1/4$.

Drop only the common field-independent final contact factor when taking partition ratios. The normalized charge Pfaffian is nonnegative and its square equals the fine determinant in dimension $12V$. It lies between $(m+1/(4\Lambda))^{6V}$ on the trial set and $(m+33/4)^{6V}$ globally. For every $m\ge0$ their per-power ratio is at most $33\Lambda$. Consequently, writing $Z_\beta$ for the integral on this convention,
$$
 \frac1V\log\frac{Z_{\beta/2}}{Z_\beta}
 \le A(\beta)
 :=48\beta r^2+6\log(33\Lambda)-4\log H(r)-\frac4{81}\log H(a).
                                                                    \tag{1}
$$
This is a comparison at unchanged $m,t$. Thus Jensen and exponential Markov give
$$
 \frac{\mathbb E_\beta E}{V}\le\frac{2A(\beta)}\beta,\qquad
 \mathbb P_\beta(E\ge Vu)\le\exp[V(A(\beta)-\beta u/2)].
                                                                    \tag{2}
$$
For $r\le1$, $H(r)\ge r^3/(3\pi)$ by the displayed radial integral. In particular $A(\beta)\le48+6\log(33\Lambda)+4\log(3\pi)+12\log(10000)+6\log(1+\beta)-(4/81)\log H(a)$. These estimates include the massless endpoint and do not require a lower bound on the Pfaffian for arbitrary histories.

## Averaged incoming path errors

On each first edge let $W_e$ be the straight fine triple, $s_e V_e$ its actual 81-path mean, and $u_e=\|\bar U_e-V_e\|$ the first-edge polar chord (choose $V_e$ arbitrarily when $s_e=0$). Write
$$
 h_e=\frac1{81}\sum_{r\;{\rm paths}}\|P_{e,r}-W_e\|^2
     =2(1-s_e)+s_e\|V_e-W_e\|^2 .
$$
The second equality is the real quaternion pairing identity. The [exact noncommuting plaquette fillings, (9)–(10)](../../../stage40_20261124/compact/averaged_compact_coercivity.md) give $\sum_e h_e\le14\sum_p\|1-U_p\|^2=28E$. For $s_e\ge1/2$, triangle and the adjoint Lipschitz factor two imply that the squared adjoint mismatch $d_e^2$ from the straight triple obeys
$$
 d_e^2\le8u_e^2+8\|V_e-W_e\|^2\le16s_eu_e^2+16h_e.
$$
For $s_e<1/2$ one has $h_e>1$, and the adjoint squared chord is at most four, so the same bound holds. The [tilted-edge moment](physical_edge_tail.md) gives $\mathbb E_\beta(s_eu_e^2\mid\text{other links})\le4\log K/t$ for its explicit constant $K$, including $s_e=0$ by continuity of the weighted term.

In one final cell $B$, let $w_{B,e}=81^{-1}\sum_{y:e\in p_y}|p_y|$ be the weight of an interior first edge in its 81 second-level increasing-coordinate forest paths. Then the scalar of the gap theorem is $D_B=\sum_e w_{B,e}d_e^2$. The sum of weights is the average of the squared path length. The four independent offsets have mean one and variance $2/3$, so $\sum_e w_{B,e}=16+8/3=56/3$. Every individual weight is at most three: an edge in direction $i$ fixes the earlier offsets and requires the $i$-th offset to exceed its current position. Dropping the earlier constraints, the maximal length-weighted probability is $\mathbb E[|p_y|\mathbf1_{y_i\ge1}]=(2/3)(3+3/2)=3$. The forests of distinct final cells use disjoint interior edges. It follows that
$$
 \frac1{V_2}\sum_B\mathbb E_\beta D_B
 \le 1344\cdot6561\,\frac{2A(\beta)}{\beta}
        +\frac{3584}{3}\,\frac{\log K}{t}.                        \tag{3}
$$
Here $1344=16\cdot3\cdot28$, and the polar fluctuation cost uses $16\cdot4\cdot56/3=3584/3$. The expected fraction of cells with $D_B>1/4$ is bounded by four times the right hand side. In particular it tends to zero as $\beta,t\to\infty$, uniformly in the compatible volume and $m\ge0$.

There is also a whole-volume exponential estimate. The pointwise bound gives $\sum_BD_B\le1344E+48\sum_e s_eu_e^2$. The one-edge exponential moment holds conditional on all other edges and on the entire fine configuration. Successive conditional expectations therefore bound the complete fine-conditional moment of $\exp[(t/4)\sum_e s_eu_e^2]$ by $K^{4V_1}$. For $0<\lambda\le\min(\beta/2688,t/192)$ this proves
$$
 \mathbb P_\beta\!\left(\sum_BD_B\ge V_2 u\right)
 \le\min\{1,\exp[V A(\beta)+4V_1\log K-\lambda V_2u]\}.          \tag{4}
$$
No source-coefficient norm or pointwise gap for the full physical matrix is inferred from a small mean density of bad cells. The two-step history law with the final gauge links integrated is essential to the conditional moments used here.

## Singular values below the good-history gap

For a given history use the actual composed row on cells with $D_B\le1/4$ and the fully fine comparison row of the gap proof on each cell with $D_B>1/4$. The same variance proof now has comparison error zero on the latter cells and at most $1/4$ on every other cell. Thus the Wilson matrix with these hybrid projected rows has Hermitian real part at least $m+1/(4\Lambda)$. Starting with the actual matrix, add $Q_{{\rm fine},B}^\dagger Q_{{\rm fine},B}/4$ for each cell with $D_B>1/4$. The resulting matrix is the hybrid one plus the nonnegative actual projections on those cells. It has the same lower bound. The added operator has rank at most twelve per such cell.

If a singular subspace of the actual matrix with singular values strictly below $m+1/(4\Lambda)$ had dimension greater than this total rank, it would contain a unit vector annihilated by the addition. On that vector the corrected and actual matrix coincide, contradicting the corrected real-part lower bound. Therefore the actual massless endpoint and all $m\ge0$ satisfy
$$
 \frac{\mathbb E_\beta\#\{\text{fine singular values}<m+1/(4\Lambda)\}}{12V}
 \le \frac{\mathbb E_\beta\#\{B:D_B>1/4\}}{V}
 \le\frac{4}{6561V_2}\sum_B\mathbb E_\beta D_B .
$$
The count includes multiplicities. The auxiliary rank corrections only establish the inequality for the original matrix; they are absent from the physical weight in this expectation.
