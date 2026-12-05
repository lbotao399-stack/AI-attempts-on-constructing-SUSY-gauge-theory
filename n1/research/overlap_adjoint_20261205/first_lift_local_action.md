# Exponential locality of the physical first-step logarithm and Schur kernel

Issue #305, adjoint overlap C15. Li Botao, operator. OpenAI Codex, derivation. Input main `4c5eca75db969d1e115854f00fcf1255184fb0fc`. Use the [November Wilson sign](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L52-L63), the [physical first block](uv20_exact_blocking.md) and the [reviewed collar bound](donor334-first-lift-review.md). For the full admitted thermal link field, $0\le m\le1$, set $L_m=D_m+Q_3^*Q_3$ as in the first block. Its scalar Majorana density has a local logarithm with exponentially small truncation error **per fine site**, uniformly in the cutoff and through $m=0$. The same construction bounds the first Schur operator between distant coarse sites. The constants below depend only on the collar and the width-three stencil.

### A norm-convergent expansion with an exponential weight on path length

Write $P=Q_3^*Q_3$. Since $D_m^*D_m\le\operatorname{Re}D_m$ and $P^2=P=P^*$, the quadratic inequality $(D_m-P)^*(D_m-P)\ge0$ gives
$$
 L_m^*L_m\le2(D_m^*D_m+P)\le2\operatorname{Re}L_m,\qquad
 \|1-L_m/2\|\le\sqrt{1-1/312}.
$$
Here $\operatorname{Re}L_m\ge1/156$. This choice of the constant in the convergent series was suggested by the independent fine-gap reviewer.

For the complex link coordinates use the [original oriented-link chart](marked_locality.md), with inverses on reverse paths, also in the extension of $Q_3^*$. The Wilson operator satisfies $\|H\|\le7$, $\|1-H^2/49\|\le97/98$ on the real collar. On a sufficiently small, volume-independent simultaneous coordinate polydisc the latter norm is at most a fixed $q'<1$, and $\|H\|\le8$. Indeed each of the eight hops changes by at most the largest oriented-link matrix perturbation, which tends to zero with the common radius. The adjoint of $Q_3$ on the real slice extends by the reversed transports with the same $1/9$ coefficients. These length-eight paths have uniformly bounded perturbation norms, by the disjoint cell decomposition.

Let $L_{m,K}$ retain the Wilson-sign terms of order zero through $K$. Split $1-L_m/2$ into the one finite polynomial $1-L_{m,K}/2$ and the individual higher sign terms with their coefficients from $-L_m/2$. Denote these pieces by $B_0$ and $B_n$ for $n>K$, respectively. Their fine path lengths are at most $d_0=\max(2K+1,16)$ and $d_n=2n+1$. Each higher piece has norm at most $C(q')^n$ on the polydisc, since its binomial coefficient divided by $4^n$ is at most one. Choose $K$ so that the sum of these bounds is less than one eighth of $1-\sqrt{1-1/312}$. On the real slice $\|B_0\|$ is bounded by $\sqrt{1-1/312}$ plus that tail. As a fixed finite polynomial in bounded hops and disjoint cell transports, $B_0$ has a modulus of continuity in the common coordinate radius independent of volume and background. Shrink the radius to $h>0$ so that its perturbation is less than one further eighth of the margin. It follows, by domination by a geometric series for small positive $\eta$, that
$$
 \sum_{\substack{n=0\ {\rm or}\ n>K\\{\rm polynomial\ pieces}}}
       e^{\eta d_n}\sup_{\rm tube}\|B_n\|\ \le \rho<1.
$$
The finite polynomial $B_0$ is kept intact in its norm. Taking absolute values of its individual lattice paths would discard the contraction.

An ordered product of pieces has assigned length equal to the sum of their $d_n$. It is a polynomial in real transports continued to the chart, whose individual paths use at most that many links. The sum of the norms of all products of $j$ pieces, weighted by the exponential of their assigned lengths, is at most $\rho^j$. For $j=0$ the product is the identity. Thus both
$$
 \log L_m=(\log 2)1-\sum_{j\ge1\ {\rm powers}}(1-L_m/2)^j/j,
 \qquad L_m^{-1}=\tfrac12\sum_{j\ge0\ {\rm powers}}(1-L_m/2)^j
$$
admit polynomial truncations by total assigned length $R$, with operator norm errors at most $C e^{-\eta R}$ throughout the tube. The first equality uses the branch real on the positive real axis. The path counts refer to the actual links, including internal transports, and use the original thermal seam signs.

### Local density, link variations and the first Schur operator

For a fine site $x$, put $a_x(U)=\tfrac12\operatorname{Re}\operatorname{tr}_{x}(\log L_m)_{xx}$, where the trace is over its twelve fine spin and colour coordinates. The endpoint orientation and $|\det C|=1$ give $\log\operatorname{Pf}(CL_m)=\sum_{x\ {\rm fine\ sites}}a_x$. Each $a_x$ is invariant under site gauge changes since its diagonal block transforms by conjugation. Its length-$R$ approximation uses only closed paths from $x$ of length at most $R$ and differs by at most $C e^{-\eta R}$. In particular two admitted fields agreeing on that ball have local densities differing by at most $2C e^{-\eta R}$, even across different fine-index sectors.

For a list of $k$ marked real link-coordinate derivatives in this chart, a term contributes to the diagonal derivative only if a closed path from $x$ can visit all its marked links. Write $d$ for the shortest such walk, with repetitions of the same marked link allowed to be differentiated on a single visit. Products with assigned length below $d$ have zero derivative. Apply Cauchy's estimate to the complex trace tail before taking real parts, on circles of radius $h/2$. The absolute derivative is bounded by $C k!(2/h)^k e^{-\eta d}$ after adjusting $C$ for the integer truncation. In particular, for a fixed order $k\ge1$ and a fixed first link, summing the absolute bound over $x$ and all other $k-1$ link locations costs a finite constant independent of $V$. For walks of length at most $t$ these $k$ locations are all within distance $t+1$ of the fixed link, giving at most $C_k(1+t)^{4k}$ choices. Summing this polynomial against the exponential proves the assertion. The derivatives of the physical collar weight are a separate factor from these Majorana derivatives.

The inverse truncations likewise vanish between fine sites farther apart than their assigned length. Multiplication by $Q_3$ and its reversed transports on the two sides adds at most sixteen steps. Hence the original first Schur matrix $1-Q_3L_m^{-1}Q_3^*$ has blocks bounded by $C e^{-\eta d}$ for fine-grid distance $d$ between its coarse roots, after absorbing sixteen steps into $C$. For marked derivatives use the shortest walk from one root to the other through the marked links, with the same Cauchy bound up to this fixed adjustment. The physical coarse precision multiplies this matrix by $3C'$ with the original coarse charge matrix $C'$.

Finally let two of the disjoint finite charge insertions in [the fixed-data proof](fixed_block_data_charge_insertion.md) act at a separation $s$ between their fixed supports in the fine grid. Assume the four configurations in the flip square are admitted. At each site the mixed finite difference of $a_x$ uses only products that can see both supports. With $d_x$ the greater of the distances of $x$ from the two supports (distance to their endpoint sets), lengths smaller than $d_x$ see at most one. The mixed difference is bounded by $C e^{-\eta d_x}$. Since $d_x\ge s/2$ and $d_x$ is at least the distance to the first support, summation over $x$ gives
$$
 \left|\Delta_1\Delta_2\log\operatorname{Pf}(CL_m)\right|
 \le C_\epsilon e^{-\eta s/4}.
$$
The cardinality of each support is fixed at this tolerance. The periodic lattice sphere counts are bounded above by those in the infinite grid up to a fixed dimension constant. This estimate covers finite flips in disconnected sectors without differentiating a path between them. It applies before integration over the coarse gauge fiber. Control of the generated interactions after that integration and their quantitative November iteration budgets remains open.
