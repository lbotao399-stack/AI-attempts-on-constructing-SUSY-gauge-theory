# The second mean at fixed final gauge field

At bare mass $-1/2592\le m\le0$, fix any final gauge field on a torus admitting both ratio-three blocks. Integrate the fine and intermediate gauge fields against the Wilson law, both October kernels and the absolute joint Majorana Pfaffian. For the original second lift $L_2=D_1+Q_2^\dagger Q_2$ one has, at every finite stiffness,
$$
\mathbb E\,\operatorname{Re} L_2\ \ge\ \frac{139}{864}I\ >\ \frac{1}{72}I .
$$
The result holds for any positive probability invariant under fine gauge transformations equal to identity at the embedded final sites. This includes the positive first lifted body and the absolute bare Pfaffian wherever the corresponding probability is defined. The fine and intermediate connections are integrated in the original lattice frame. [October gauge covariance](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/History.lean#L119-L129) · [Original matrices, equation (3)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4554ba9c48940114ffe0a37a03b298b3ee4cf39b/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md) · [Normalization of the fixed-final law](joint_pfaffian_boxes.md)

## A bound on one class of intermediate sites

Use the squared counting norm on spin and adjoint color. Write $W$ for the fine Wilson kinetic quadratic form on a fine spinor $x$, one half of the sum of squared transported differences on positive fine bonds. Let $Q_1$ be the first centered all-shortest-path block. On a fine $3^4$ cell $C$, choose its endpoint uniformly, choose a shortest path uniformly conditional on the endpoint, and let the random vector be the endpoint spinor transported to the center. Eighty-one times its variance is $\|x_C\|^2-\|(Q_1x)_C\|^2$. Measuring the squared deviation from the center spinor bounds this variance from above. Cauchy–Schwarz on a path of length $k$ costs $k$ times its sum of squared edge differences. At each depth the total endpoint-weighted edge count, with the factor 81 restored, is at most the sum of all endpoint depths, which is $4\cdot2\cdot3^3=216$. Signed coordinate permutations act transitively on the edges at that depth. Their counts from depth one to four are $8,48,96,64$. Thus every edge coefficient is at most $27$. With $W_C$ the internal fine kinetic energy,
$$
 \|x_C\|^2\le\|(Q_1x)_C\|^2+54W_C,\qquad
 \|Q_1\|\le1.
$$

Let the intermediate spinor $y$ be supported in one residue class modulo three in all four coordinates. Each site of this class is the center of a distinct $3^4$ box of intermediate sites. View the fine cells indexed by those centers as the central fine cells. For each central fine cell compare its spinor norm with that of each of its eight neighboring fine cells. Match corresponding fine sites by three straight fine edges. The reverse triangle inequality, unitarity and Cauchy–Schwarz bound each squared difference of cell norms by three times the sum of the matched edge energies, counted with their path multiplicities. On a nine-site line the six translated paths from the three central sites, in both directions, use each edge at most three times. The boxes for different centers are disjoint. The sum of these squared norm differences over all centers and neighbors is therefore at most $18W$. All estimates use the original thermal signs on the edge transports.

Write $B=\|Q_1x-\sqrt3 y\|$, and $B_{\rm c},B_{\rm n}$ for its restrictions to the centers and their neighbors. Take the Euclidean norm over center–neighbor pairs. Each center occurs eight times, the neighboring cells are all distinct, and $y$ vanishes there. The triangle inequality and the cell estimate give
$$
 \sqrt3\|y\|\le B_{\rm c}
 +\frac{B_{\rm n}}{\sqrt8}
 +\left(\frac32+\sqrt{54/8}\right)\sqrt W .
$$
Indeed the center-cell norm is at most the norm of all neighbor cells divided by $\sqrt8$, plus $\sqrt{18W/8}$. The norm of the neighbor cells is at most $B_{\rm n}+\sqrt{54W}$. Since $B_{\rm c}^2+B_{\rm n}^2\le B^2$, the squared total coefficient on $B,\sqrt W$ is $81/8+9\sqrt3/2<18$. Consequently $B^2+W\ge\|y\|^2/6$. Summing the cell variance bound also gives $\|x\|^2\le54W+2B^2+6\|y\|^2$. Hence
$$
 W+B^2+m\|x\|^2
 \ge\frac{47}{48}(W+B^2)-\frac{\|y\|^2}{432}
 \ge \frac{139}{864}\|y\|^2 .
$$
Set $x=\sqrt3 L_1^{-1}Q_1^\dagger y$, where $L_1=D_W+Q_1^\dagger Q_1$ is the original first lift. The left hand side is exactly $\operatorname{Re}\langle y,D_1 y\rangle$ by the first Schur equation. The bound applies to each residue class for every pair of gauge configurations.

## Integration over the remaining gauge rotations

Any independent rotations of the intermediate sites which fix the embedded final sites lift to a fine gauge transformation: prescribe its values at the embedded intermediate sites and take identity elsewhere. The original Schur operator transforms by intermediate-site conjugation. The October density is covariant with the restricted rotation on its output links. For the second kernel that rotation is identity on the fixed final field. The oriented Majorana Pfaffian is invariant under the induced congruence because the adjoint rotations have determinant one. The same argument applies to its absolute value. Haar integration of a single adjoint rotation is zero, so the mean operator has zero entries between distinct intermediate sites whenever at least one lies outside the embedded final centers. Only the block on all final centers together and the diagonal blocks at other sites remain. The center block lies within one residue class, and each remaining individual site lies within its own class. Apply the preceding bound on those subspaces and add $Q_2^\dagger Q_2\ge0$. This proves the stated mean bound with the final field held fixed. It persists under integration over its positive marginal.

For the signed joint Pfaffian write $p_-$ for the negative-sign probability in the normalized absolute law. Conditional on either sign of positive probability, the same gauge invariance holds. Also $\operatorname{Re}L_1^{-1}\ge0$ and $\|Q_2\|\le1$, so $\operatorname{Re}L_2\le4I$. For $p_-<1/2$ the signed normalized Hermitian mean is at least
$$
 \frac{(1-p_-)139/864-4p_-}{1-2p_-}\, I .
$$
It exceeds $I/72$ if $p_-<127/3571$. Estimating this probability on the interacting critical trajectory and controlling the two marked Ward insertions remain open. At fixed fine field the integration over independent intermediate-site gauge rotations used here is unavailable. The [fixed-fine conditional threshold](flat_threshold.md) and the [sampled spectral edges](joint_pfaffian_boxes.md) concern those different observables.
