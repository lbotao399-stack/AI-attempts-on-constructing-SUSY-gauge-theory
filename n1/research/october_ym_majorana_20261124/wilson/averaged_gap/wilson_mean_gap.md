# A volume-uniform mean gap for Wilson-distributed fine fields at weak coupling

Use the original four-dimensional $SU(2)$ Wilson probability at inverse coupling $\beta$ for $U$, followed by the first October transition for $V$. Fix the ratio-three patch with convolution order $J$ and its original branch hypotheses. On tori admitting both blocks, take each period larger than the patch box below. Uniformly in the outgoing stiffness $z\ge0$, the original bare mass $-1/2592\le m\le0$, and these volumes, all sufficiently large $\beta$ satisfy
$$
\mathbb E_{U,V}\operatorname{Re}L_2(U,V)\ \ge\ \frac{173}{8208000}I.
$$
Here $L_2$ is the second Schur matrix in [PR 167, equation (3)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4554ba9c48940114ffe0a37a03b298b3ee4cf39b/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md). The expectation acts on deterministic intermediate spinors in the lattice frame.

### A single fine nine-cell

Let $R=3(J+3)$ be the published patch radius and let $D=2R+8$. The cube of coordinate radius $R+4$ about a nine-cell center contains its $3^4$ first-cell centers, their frame patches and the straight three-edge connectors used by its internal second-cell bonds. Work on an embedded lift of this cube. The thermal spin sign is locally trivial there. Write $\epsilon$ for a bound on the fundamental chord of every plaquette in this cube. In $SU(2)$ this chord is the operator norm of the fundamental matrix minus the identity, and its square is twice the plaquette price. Trivialize along coordinate-ordered paths from the lowest corner. Inserting one positive step at the end of such a path and moving it to its ordered position uses at most $3D$ elementary plaquette swaps. Thus all internal fine links in this frame have fundamental chord at most $\delta=3D\epsilon$. Their adjoint errors are at most $2\delta$, by conjugating a unit Lie-algebra vector. [Original chord and price](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Gauge/MatrixGroup.lean#L110-L152)

Put $n=(2R+1)^4$, the number of sites in a frame patch. An ordered path in the patch has at most $8R$ steps. In the minimizing branch the constant frame has score at most $(8R\delta)^2/2$. For each $x$, keep only the terms with endpoints $(x,0)$ in the nonnegative average defining that score. Some order has transported chord at most $8Rn\delta$, since the score averages the endpoint pairs with weight $1/n^2$. The minimizing frame has value one at zero and travel from $x$ to zero costs at most $4R\delta$. Its value at $x$ therefore has chord at most $(8n+4)R\delta$. In the axial branch the normalized frame is a product of two ordered transports with total length at most $12R$. The same bound holds for every tag.

Every connector now has chord at most $E=[2(8n+4)R+3]\delta$. When a connector value is selected as prediction its chord is at most $E$. For a minimizing prediction, comparison with the identity gives weighted mean squared chord from the connectors at most $E^2$. At least one connector of positive weight has chord distance at most $E$ from this minimizer, giving predictor chord at most $2E$. This estimate permits either source branch and every tag of positive likelihood. The change of frame uses gauge covariance of the centered frames and the connector endpoints. [Frames and predictors](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Patch.lean#L102-L187) · [Connector and noise conventions](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean#L34-L74)

Couple each outgoing bond at its prediction to a bond at identity prediction using the same central noise. The adjoint link errors are at most $4E$ for every noise realization and stiffness. Each path in a block has length at most four. The normalized disjoint averages have operator norm at most one, so the first block differs from its flat reference by at most $8\delta$ and the second by at most $16E$. Retain just the internal Wilson kinetic edges of the nine-cell. The error in their half-sum of squared covariant differences is at most $8\delta\|x\|^2$ on the fine spinor $x$, by the valence eight and the edge cross term. The row $(Q_1,-\sqrt3 I)$ has norm at most two, so changing its squared norm costs at most $32\delta(\|x\|^2+\|y\|^2)$ for the intermediate spinor $y$. The second Gram form changes by at most $32E\|y\|^2$.

The [flat cell proof](conditional_coarse_gap_review.md) uses only these internal kinetic edges. Its expected joint form has lower bound $\kappa=173/2052000$ by the $1/633$ projection comparison and the nine-cell variance bound. Choose
$$
\epsilon=\frac{\kappa}{6D\{40+32[2(8n+4)R+3]\}} .
$$
Then $40\delta+32E\le\kappa/2$. Call the cell good if each of its enclosing plaquettes meets this threshold. Every good cell supplies $\kappa/2$ times its joint norm squared. Every other cell supplies at least $m$ times its joint norm squared since only the bare mass can contribute negatively. The omitted intercell kinetic edges are nonnegative. These inequalities are conditional on the entire $U$ and average the actual outgoing kernel.

### The probability of a bad cell

At $v$ fine sites there are $4v$ positive links and $6v$ plaquettes. For $\beta\ge1$ restrict all fundamental link angles to $[0,\beta^{-1/2}]$. Their Haar mass per link is at least $8\beta^{-3/2}/(3\pi^3)$ by $\sin t\ge2t/\pi$. Every plaquette has chord at most $4\beta^{-1/2}$ and price at most $8/\beta$. If $Z$ is the Wilson partition function for product probability Haar, the relative entropy of the Wilson law against Haar gives $\beta\mathbb E(\mathrm{energy})\le-\log Z$. Translation and axis symmetries make all plaquette means equal on the isotropic torus. On a rectangular thermal torus translation gives a common mean in each plane; any one plane's mean is at most $\mathbb E(\mathrm{energy})/v$. Thus the following bound covers both geometries:
$$
\mathbb E(\mathrm{price\ of\ any\ plaquette})
\le\frac{48+4\log(3\pi^3/8)+6\log\beta}{\beta}.
$$
At most $6(D+1)^4$ plaquettes occur in the cube. Markov's inequality and the union bound therefore give a bad-cell probability at most
$$
p_\beta=\frac{12(D+1)^4}{\epsilon^2}\,
\frac{48+4\log(3\pi^3/8)+6\log\beta}{\beta}.
$$
The estimate is local and uniform in total volume. [October finite Wilson law](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Wilson/Law.lean#L37-L83)

### The first inverse on bad cells

Set $h=47/2592$. The original first-lift bound is $\operatorname{Re}L_1\ge hI$. Weight fine sites by $W(x)=e^{a d(x,x_0)}$, where $d$ is periodic graph distance and $a=\log(1+h/18)/8$. Conjugating the eight Wilson shifts by $W$ costs at most $8(e^a-1)$. Each $3^4$ cell block of $Q_1^\dagger Q_1$ has block-entry norm at most $1/81$, row and column sums at most one, and range at most eight. Its conjugation costs at most $e^{8a}-1$ by the row-column norm bound. Thus $\|WL_1W^{-1}-L_1\|\le9(e^{8a}-1)=h/2$. The inverse between two fine sites has block norm at most $(2/h)e^{-a d(x,x_0)}$, uniformly in all fine links.

In the joint Schur test take $x=\sqrt3 L_1^{-1}Q_1^\dagger y$. Its norm at each site is bounded by $\sqrt3$ times the convolution of $(2/h)e^{-ad}$ with the scalar function equal to $\|y\|/9$ on each of its 81 children, where $\|y\|$ here denotes the norm at the parent site. This scalar function has full squared norm $\|y\|^2$. The convolution kernel has counting norm at most
$$
K=\frac2h\left(\frac{1+e^{-a}}{1-e^{-a}}\right)^4 .
$$
The pointwise majorant is independent of $U$. For each site its enclosing bad-cell indicator has expectation at most $p_\beta$. Young's convolution inequality bounds the expected fine squared norm on the bad cells by $3p_\beta K^2\|y\|^2$. The corresponding intermediate bound is $p_\beta\|y\|^2$. Substituting the Schur test into the conditional joint inequality and then averaging $U$ gives
$$
\mathbb E_{U,V}\operatorname{Re}L_2
\ge\left[\frac{\kappa}{2}
 -\left(\frac{\kappa}{2}+\frac1{2592}\right)(1+3K^2)p_\beta\right]I .
$$
For fixed $J$ the bracket is at least $\kappa/4$ for all sufficiently large $\beta$. This proves the stated bound even when $z$ varies with $\beta$. The constants are sufficient bounds and give no estimate here of a practical simulation threshold. The sampled spectral edges at fixed couplings and the signed Ward denominator have different orders of averaging.
