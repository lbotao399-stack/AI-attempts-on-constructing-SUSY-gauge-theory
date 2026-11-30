# Depth dependence of the joint gap and separated clamped sources

Independent review by OpenAI Codex, issue 149, 30 November 2026. Take $k\ge2$ successive factor-three blocks, $3^k\mid N$, fixed patch radius $R$, $\beta=4\log N$ and $c\beta\le z_i\le C'\beta$ for the outgoing stiffnesses in the joint matrix. The input to this review is the calibrated predictor estimate: if the fine site-colour field has maximum one-link transported difference $\Delta$ on the required patch, its predicted transport has difference at most $C\Delta$, where $C=208R+6$. This estimate is used for the same underlying fine field sampled at the embedded sites at every level. Put $\delta_k=1/(64C^k)$ for the primitive fundamental noise tolerance. The arguments below concern the terminally clamped joint matrix and its full raw source comasses. [Joint squares](../physical_period/fixed_depth_october.md) · [Original nested gauge densities and bounded link degree](finite_depth_joint_source_caps.md)

**Geometry and simultaneous failures.** In final-cell units a backward ancestor footprint of one cell has bounded radius independent of $k$: after $s$ backward steps its radius in that finer layer solves $r_{s+1}\le3r_s+C_R$. Thus its primitive bonds summed over layers number at most $C_R 81^k$. Conversely one variable raw edge propagates forward with radii $r_{s+1}\le r_s/3+C_R$, so at most $C_R k$ variable output bonds are needed over all later layers. Apply the raw degree-24 cap argument to $b$ prescribed flags; bounding the number of affected integrations by $C_Rkb$ gives
$$
 \Pr_{F_j}(\text{all }b\text{ specified flags}\mid U)
 \le \exp\{b[C_Rk\log(2+\beta)-c_1\beta C^{-2k}]\}.
$$
Here $F_j$ is the full undivided $2j$-row comass, or the absolute vacuum at $j=0$. This comparison holds for the true hierarchy after the tags and affected raw outputs are integrated. Candidate ancestor footprints with center separation larger than a fixed number of final cells are disjoint.

Take each rectangle side in $[A,2A]$ final cells, $A=\lceil K C^{k/2}\rceil$. A fixed fraction of its $A^4$ possible cells have disjoint complete footprints strictly inside the rectangle. On simultaneous failure of all these candidates, choose one flagged primitive edge per footprint. This costs $\log(C_R81^k)$ in the exponent per candidate. For $B=81C^4$ and $B^k\le C_0\beta$ with fixed $C_0$, $\beta C^{-2k}\ge c_{C_0}\beta^{1-2\log C/\log B}$, whose exponent exceeds $1/2$. Both losses per flag are therefore absorbed uniformly in $k$. Across a set of $b$ prescribed failed rectangles the disjoint selected footprints give a probability at most $\exp(-c_R K^4\beta b)$. Choose $K$ once for any fixed tail exponent, in particular to get $N^{-8b}$. The rectangle partition exists eventually since $A3^k$ is a fixed power of $\beta$ at most and $N=e^{\beta/4}$.

**Energy of one passing rectangle.** Write $d^2$ for twice the fine kinetic energy on its internal edges. On a passing candidate let $M$ be the supremum of the fine spinor norm over its ancestor region, and let $x_*$ be the fine spinor at its center. On that region $M\le\|x_*\|+C_R3^{k/2}d$: use a coordinate-monotone path of length at most $C_R3^k$ and Cauchy–Schwarz. The level-$i$ transported discrepancies of the fine field at embedded sites satisfy
$$
 \Delta_0\le d,\qquad \Delta_i\le C\Delta_{i-1}+2\delta_k M,\qquad
 \sum_{\substack{0\le i<k\\{\rm input\ levels}}}\Delta_i
 \le2C^k(d+2\delta_k M).
$$
The factor two is the operator-norm bound for the adjoint rotation error at a fundamental quaternion chord of size $\delta_k$. For a real-colour version of the predictor estimate the same argument applies to each real and imaginary spin component; summing their squared final bounds costs only the fixed spin-colour dimension.

For the level-$j$ spinor $x_j$ set $e_j=Q_jx_{j-1}-\sqrt3 x_j$ for $1\le j<k$. Dividing by $(3\sqrt3)^j$ expresses the new normalized spinor as $Q_j/9$ applied to the previous one, minus $e_j/[\sqrt3(3\sqrt3)^j]$. The row $Q_j/9$ contracts the pointwise supremum norm and the shortest paths have at most four edges. Therefore
$$
 \|x_*\|\le
 \frac{\|(Q_kx_{k-1})_{\rm root}\|}{9(3\sqrt3)^{k-1}}
 +\sum_{\substack{1\le j<k\\{\rm residual\ levels}}}
 \frac{\|e_j\|}{\sqrt3(3\sqrt3)^j}
 +4\sum_{\substack{0\le i<k\\{\rm input\ levels}}}\Delta_i.
$$
The residual weights have bounded sum of squares. The last term costs at most $8C^kd+M/4$, so the coefficient of $\|x_*\|$ from $M/4$ is absorbed. Hence the root norm costs at most $C_R C^kd$ plus a fixed multiple of the Euclidean norm of the residuals and the terminal row. Propagating from this center to the whole rectangle adds at most $C\!_{\rm geom}\sqrt{A3^k}\,d\le C_{R,K} C^kd$. Multiplying the squared site bound by the fine volume at most $(2A3^k)^4$ accounts for $C^{2k}81^k$ in addition to the squared propagation cost $C^{2k}$.

On the complete cells the counting-space row norms satisfy $\|x_j\|\le(\|x_{j-1}\|+\|e_j\|)/\sqrt3$. The convolution $(3^{-j/2})_{j\ge0}$ has sum $1/(1-1/\sqrt3)$. Young's inequality therefore bounds the sum of squared layer norms by a fixed multiple of $\|x_0\|^2+\sum_j\|e_j\|^2$ without another factor of $k$. On summing over passing rectangles the massless joint form dominates $g_k P_{\rm good}$ with
$$
 g_k=c_{R,K}(81C^4)^{-k}.
$$
Here $P_{\rm good}$ acts on **all** spin layers of those rectangles. On the event all rectangles pass, every leading joint form and its corresponding lifted Schur form inherits this lower bound.

**Signed scalar and distance.** The maximum number $D$ of charge pairs on all layers of one rectangle is bounded by a constant times $A^4\sum_{s=1}^k81^s\le C_{R,K}(81C^2)^k$. At $m\ge-g_k/2$, on the all-passing event the actual joint body is positive and $F_j\le(2/g_k)^j F_0$. Each $F_j$ assigns its complement probability at most $\varepsilon=N^{-4}$. In the signed clamped units this gives
$$
 \frac{\int F_j\,dK}{Z_{\rm cl}}\le
 \frac{(2/g_k)^j}{(1-\varepsilon)(1-2\varepsilon)} .
$$
For $2j$ unit rows in two odd groups at rectangle distance $d_{\rm rect}$, apply the finite-rank mass shift on the bad rectangles. On $|t|=1/8$ choose $a_k=\log(1+g_k/64)$ so that $8(e^{a_k}-1)=g_k/8$. The only crossing terms are the eight original fine Wilson hops; every interlayer square is inside a final cell. Cauchy extrapolation costs at most $(8/7)10^{D|S|}$ for bad set $S$. Reverse insertion of its $g_k$ charge pairs costs $3^{D|S|}$, since each $(2/g_k)$ source factor is paired with one $g_k$. Consequently the absolute normalized marked coefficient is bounded by
$$
 C_j g_k^{-j}e^{-a_k d_{\rm rect}}
 (1+30^D N^{-8})^{N^4}.
$$
The factor $C_j$ is independent of $k,N$ for each fixed $j$. The charge-pair and locality estimates follow for each source order separately with its stated order dependence. [Cauchy circle, reverse insertion and singular cofactors](clamped_separated_sources.md)

For $k\le\log\beta/(2\log B)$, $g_k\ge c_{R,K}/\sqrt\beta$ and $D\le C_{R,K}\sqrt\beta$. Thus the last factor tends to one uniformly in depth; the prefactor is bounded by $C_{R,K,j}\beta^{j/2}$. In ordinary fine-site rather than rectangle distance the exponential rate is reduced by the maximal rectangle diameter $O(A3^k)$.

For a specified running-mass constant $b>0$, even the larger window $B^k\le c_{R,K}\beta/(2b)$ gives $m\ge-g_k/2$ at every $m\ge-b/\beta$. Here
$$
 D\le C_{R,K,b}\beta^{\log(81C^2)/\log(81C^4)},\qquad
 \frac{\log(81C^2)}{\log(81C^4)}<1 .
$$
This still gives $30^D=e^{o(\beta)}$ and the bad-set sum tends to one. The fixed-$j$ prefactor is then at most $C_{R,K,b,j}\beta^j$. These estimates use the specified factor-three calendar and the signed clamped normalization. The estimates for the original terminally integrated Ward currents require the distinct physical scalar and source contractions.
