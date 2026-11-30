# A signed second-lift bound with one free temporal Haar coordinate

Issue 149, Wilson–Majorana B08/C15. Calculation by OpenAI Codex for Li Botao, 30 November 2026. Input `3ab7531ff184d7f369712c4190f231d1d7dbe29b`. With $9\mid N$, $N\ge36$, and $\beta/\log N$ tending to a positive finite limit, take the two original October blocks and the original signed bare sea at $-4803/(10000\beta)\le m\le0$. On the fibers below the Hermitian part of the conditional mean of the second lift $L_2$ exceeds $I/48$ for all sufficiently large $N$. The estimate is uniform in the prescribed temporal data, the raw clover links and every outgoing stiffness. In particular it exceeds $I/72$ at $m=-12/(25\beta)$. [Original Schur form](../physical_period/neumann_second_lift.md) · [Full-raw-temporal-field signed estimate](conditional_angular_forest.md)

**The one free coordinate.** Put $t=N/3$ and prescribe the spatial links in fine-time slabs $[-1,1]$ and $[t-2,t+2]$. Their only embedded intermediate times are $0,N/9$. Choose a residue modulo three different from both these times modulo three. At every embedded intermediate site whose intermediate time has the chosen residue, designate the embedded fine vertex as an anchor. At each anchor leave its incoming and outgoing fine temporal links free but fix their ordered product. Prescribe every other temporal link. The cut pairs are disjoint. Each complete temporal Polyakov matrix and the four clovers at $0,t-1,t,t+1$ are fixed. In particular every fine temporal edge internal to the two marked slabs is prescribed.

For each anchor $i$ on a temporal line, let $X_i$ be the transporter from time zero on its line to $i$ in positive time order. All preceding cut pairs on that line enter $X_i$ only through their prescribed products. If $A,B$ are the links of its own cut pair, the map $(A,B)\mapsto(A,AB)$ preserves product probability Haar. Thus at prescribed products all $X_i$ are independent Haar coordinates before insertion of the physical weight. Connect all anchors in one tree. For each tree edge oriented from parent $i$ to child $j$, let $P_{ij}$ join their bases by a prescribed spatial path at time zero. Prescribe the open transporter $K_{ij}=X_i^{-1}P_{ij}X_j$. Then
$$
 X_j=P_{ij}^{-1}X_iK_{ij}.
$$
Successive Haar translations give one free $SU(2)$ root coordinate globally for every compatible set of observations. The remaining spatial links retain the original Wilson–Pfaffian law. The absolute probability $p$ of a negative bare Pfaffian obeys $p\le Ce^{-c\beta^2}$ after integration of the root coordinate, since the bound is uniform at every full raw temporal assignment and the signed conditional partition is positive there. The normalized outgoing October kernel preserves this ratio. [Explicit Haar disintegration and physical sign comparison](signed_mean_second_lift.md)

Choose a root gauge rotation and propagate it to the other anchors along the tree by conjugating with the prescribed $K_{ij}$. Set the gauge transformation to identity at every other fine vertex. It preserves the prescribed observations, acts on the one free root coordinate by right translation and preserves the bare Pfaffian sign. The original intermediate matrix is conjugated by its restriction to the embedded sites. Haar integration gives zero for an adjoint rotation, so on each sign sector the mixed blocks between the chosen time residue and its complement vanish. For the entire matrix on a single orbit, the twelve tetrahedral rotations give the exact Haar matrix mean by the first-moment and conjugation calculation. [Exact tetrahedral calculation](check_signed_mean_second_lift.py)

**The two time supports.** Use $W$ for the massless covariant fine Wilson half-gradient form on $x$ and $B=\|Q_1x-\sqrt3y\|$ for the first-block residual on an intermediate spinor $y$. Write $B_{\rm c},B_{\rm n}$ for its restrictions to the support cells and their distinct matched neighboring cells. For the single-residue support the two straight matches per center give $W+B^2\ge(12/173)\|y\|^2$. [Nine-site proof](../physical_period/marked_temporal_arcs.md)

On the complementary two time residues, match each center to its unique adjacent time of the chosen residue. Every neighboring cell is used twice. Match equal fine positions by three consecutive temporal bonds. The two sets of paths into each fine neighbor three-cell run inward from opposite sides. In consecutive fine bonds from the left side to the right side of this nine-site strip the multiplicities are $1,2,3,3,3,3,2,1$. The strips are disjoint. Unitarity at the antiperiodic seam and Cauchy–Schwarz therefore bound the squared differences of the matched cell norms, summed over pairs, by $18W$. The centered-cell variance bounds the sum of squared fine norms of distinct neighbors by $B_{\rm n}^2+49W/2$, since $y$ vanishes there. The contraction of $Q_1$ on each central cell now gives
$$
 \begin{aligned}
 \sqrt3\|y\| &\le B_{\rm c}+\sqrt{18W}+\sqrt{2B_{\rm n}^2+49W}\\
 &\le B_{\rm c}+(3\sqrt2+7)\sqrt{B_{\rm n}^2+W},\\
 W+B^2 &\ge \frac{3}{1+(3\sqrt2+7)^2}\|y\|^2
 \ge \frac{48}{2041}\|y\|^2 ,
 \end{aligned}
$$
using $18<289/16$. The same last bound holds on the single-residue support because $12/173>48/2041$. The fine-cell variance also gives $\|x\|^2\le(49/2)W+2B^2+6\|y\|^2$. For $m\ge-1/2592$, eventually throughout the stated running interval, either compression obeys
$$
 W+B^2+m\|x\|^2
 \ge\left[\left(1-\frac{49}{5184}\right)\frac{48}{2041}
     -\frac6{2592}\right]\|y\|^2
 =\frac{1423}{67824}\|y\|^2 .
$$
Set $x=\sqrt3L_1^{-1}Q_1^\dagger y$ for the first lift $L_1$. The Schur identity adds the nonnegative second Gram form, while $\operatorname{Re}L_2\le4I$ on the full intermediate space. The two compressions exhaust the signwise matrix mean. Hence
$$
 \operatorname{Re}\mathbb E_{\rm signed}L_2
 \ge\frac{(1-p)1423/67824-4p}{1-2p}\,I
 >\frac{I}{48}\qquad\left(p<\frac{10}{269893}\right).
$$
This conditional operator bound concerns the signed mean at fixed observed products, with the remaining temporal coordinate integrated. The signed physical Ward numerator and the interacting mass tuning remain open. [Finite matched-path and rational replay](check_single_temporal_coordinate.py)
