# Four full temporal assignments suffice for the signed second-lift bound

Issue 149, Wilson–Majorana B08/C15. OpenAI Codex for Li Botao, 30 November 2026. Use the same original measure, cutoff sequence, mass interval, clover pins and observed transporters as in the [one-coordinate theorem](single_temporal_coordinate.md). Fix all of these data. The sole free temporal coordinate $X$ is the fundamental transporter from the marked base to the tree-root anchor. All fine temporal links are determined once $X$ is given.

Identify $SU(2)$ with the unit quaternions. Let $Q_8=\{1,-1,i,-i,j,-j,k,-k\}$ be the quaternion group. As an additional observation prescribe the coset $XQ_8$ for its right action on the root. Haar integration on the root disintegrates on every such orbit into eight equally weighted root values before insertion of the physical density. Indeed, averaging any integrand over right multiplication by $Q_8$ preserves its Haar integral and gives a function on the quotient. Each of the eight maps extends by the fixed tree transports to a gauge change on the fine lattice, taking spatial variables and the October output with it. It fixes all observations. Consequently all eight branches have equal positive signed vacuum and equal signwise absolute masses. Their signwise unnormalized matrix integrals are unitarily conjugate by the corresponding transported adjoint rotations.

The four distinct adjoint rotations are
$$
 I,\qquad \operatorname{diag}(1,-1,-1),\qquad
 \operatorname{diag}(-1,1,-1),\qquad \operatorname{diag}(-1,-1,1).
$$
Their sum vanishes. Their conjugates in all endpoint frames have zero first moment as well, so averaging annihilates every matrix block between the chosen time residue and its complement. Each compression retains its deterministic lower bound under every conjugation. The central gauge change $-1$ acts at every tree anchor by $-1$ and is identity elsewhere. On the intermediate adjoint matrix its action is the identity. Thus the two branches with transporter values $Y$ and $-Y$ have exactly equal signwise integrated matrices as well as equal masses.

Prescribe also the sign of the first nonzero real coordinate of $X$ in the ordered quaternion basis $(1,i,j,k)$. Either sign selects exactly one member of each central pair. This defines a Borel observation at every coset. On either outcome exactly four possible assignments of the entire raw temporal field remain, with equal signwise physical masses. Their original signed mean is identical to the eight-branch matrix mean. With $p$ the original negative-sign probability this yields
$$
 \operatorname{Re}\mathbb E_{\rm signed}L_2
 \ge \frac{(1-p)1423/67824-4p}{1-2p}\,I
 > I/48 > I/72
$$
for $p<10/269893$. The full-$T$ conditional forest estimate implies this inequality uniformly for sufficiently large $N$ throughout $-4803/(10000\beta)\le m\le0$, including $m=-12/(25\beta)$. Spatial and outgoing integrations are still performed. [Massive compressions and normalization](single_temporal_coordinate.md) · [Physical sign estimate](conditional_angular_forest.md) · [Exact four-rotation check](../physical_period/check_marked_arcs.py)

Four orientations are minimal for annihilating an arbitrary mixed color block by positive weights. For $n$ rotations $R_i\in SO(3)$ and positive weights $w_i$ of sum one, $\operatorname{tr}(R_i^T R_j)\ge-1$ follows from the eigenvalues $1,e^{i\theta},e^{-i\theta}$ of a rotation. Hence the squared Frobenius norm obeys
$$
 \left\|\sum_{\substack{1\le i\le n\\\mathrm{orientations}}} w_i R_i\right\|_{\rm F}^2
 \ge 4\sum_{\substack{1\le i\le n\\\mathrm{orientations}}} w_i^2-1
 \ge 4/n-1 .
$$
It is positive for $n\le3$. This cardinality statement concerns the zero first moment. A lower bound at a single raw temporal assignment is addressed separately in the [fixed-field proof](signed_mean_second_lift.md).
