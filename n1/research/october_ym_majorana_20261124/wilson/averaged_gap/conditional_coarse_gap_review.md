# The true outgoing gauge kernel and the mean second lifted matrix

Independent AI scope review by OpenAI Codex for Li Botao, November 26, 2026. Wilson–Majorana B08, Issue 148. PR #167 input `4554ba9c48940114ffe0a37a03b298b3ee4cf39b`. The expectations below integrate the intermediate connection $V$ against the outgoing first gauge kernel with the original fine connection $U$ fixed. The signed source functional is addressed at the end. [PR #167, equations (2)–(4)][pr]

**Exact cell.** At ratio three a coarse site $X$ has intermediate sites $3X+v$, $v\in\{-1,0,1\}^4$. Let $k(v)$ be its number of nonzero coordinates. Each of the $k(v)!$ shortest paths visits each of these directions once with its prescribed sign. The corresponding block entry is $1/9$ times their mean adjoint transport from $3X+v$ to $3X$, with the original thermal sign. The cells partition the torus, including cells crossing its periodic cut. Lift each cell to the cover before assigning paths. On $144\to48\to16$ its internal bonds are distinct on the torus. [Centered all-path comparison and original matrices][pr]

For a flat fine $U$, let $W$ be its coherent coarse transport. On the cover, the flat parallel frame based at each patch center makes every `via` identity and has zero score. Any normalized minimizer of that score has the same frame by using one endpoint at the center. Each connector therefore equals $W_e$ at every offset. Its normalized weight sum is one and its bond cost has unique zero at $W_e$. All site and bond tags give the same prediction. The exact kernel is a product of independent one-bond noises with central density $e^{-\lambda(1-\cos\theta)}/Z$ in the defining $SU(2)$ convention, where $\lambda=\beta\,\mathrm{penalty}$ and the fundamental eigenvalues are $e^{\pm i\theta}$. The adjoint mean is $qI_3$ with
$$
q=\frac{\int_0^\pi e^{\lambda\cos\theta}\sin^2\theta\,(1+2\cos2\theta)\,d\theta}{3\int_0^\pi e^{\lambda\cos\theta}\sin^2\theta\,d\theta}
=\frac{I_3(\lambda)}{I_1(\lambda)}\quad(\lambda>0),\qquad q(0)=0.
$$
Here $I_j(\lambda)=\pi^{-1}\int_0^\pi e^{\lambda\cos\theta}\cos(j\theta)d\theta$. In the numerator use $\sin^2\theta(1+2\cos2\theta)=\sin\theta\sin3\theta$, then $I_{j-1}-I_{j+1}=2jI_j/\lambda$. Its positive power series and the adjoint unitary bound give $0\le q\le1$. [Frame, cost and normalized weights][patch] · [Source noise and tag average][kernel] · [Source price][price]

Write $\tau_v$ for the coherent spin-color transport from $3X+v$ to the root. In these transported frames, $\mathbb E(Q_2^\dagger Q_2\mid U)$ has one real $81\times81$ matrix per cell times the spin/color identity. Its entry from $w$ to $v$ in the original frames is $\tau_v^\dagger M(q)_{vw}\tau_w$, with
$$
M(q)_{vw}=\frac{1}{81\,k(v)!\,k(w)!}
\sum_{\substack{p:0\to v,\ t:0\to w\\\mathrm{shortest\ paths}}}q^{|p\,\triangle\, t|}.
$$
Every unmatched edge appears once and integrates to $qI$. A common edge occurs at the same root distance in both paths. Integrating paired prefixes outward through that edge conjugates a scalar by an orthogonal matrix and leaves it unchanged. This proves the formula for paths which diverge, rejoin and share later edges. At $\beta=0$ the full October kernel is product Haar for **every** $U$. Only identical paths survive. Thus $M(0)_{vw}=\delta_{vw}/(81k(v)!)$ in the original frames for arbitrary $U$. In either case the exact conditional Hermitian part is $\operatorname{Re}D_1(U)+\mathbb E(Q_2^\dagger Q_2\mid U)$, with $\operatorname{Re}A=(A+A^\dagger)/2$.

**All-noise flat bound.** In coherent frames let $P$ be the orthogonal projection onto constant vectors on a second cell, with every scalar entry $1/81$. Then
$$
M(q)\ \ge\ P/633,\qquad 0\le q\le1 .
$$
For every $q\in[0,1]$, $q^{|p\triangle t|}$ is a Gram kernel: assign independent signs of mean $q$ to the edges and take the expectation of the product of the two path monomials. The signed permutations of the four axes leave $M$ invariant. Averaging a test vector under this finite group leaves $P$ unchanged, and its orthogonal remainder has nonnegative $M$-form since $M$ is an expected Gram matrix. It suffices to test shell-constant functions. For the shell sums as coordinates the comparison is $B(q)-\mathbf1\mathbf1^T/633\ge0$, where $B_{kl}$ is the average of $q^{|p\triangle t|}$ on ordered path pairs of lengths $k,l$. The path counts per shell are $1,8,48,192,384$. At $q=0$, $B$ is diagonal with inverse these five counts. Weighted Cauchy–Schwarz gives the optimal constant $1/(1+8+48+192+384)=1/633$. At $q=1$, $M=P$. For the interior, the table gives an exact Sylvester certificate for each leading minor. After removing $q^a(1-q)^b$ from its polynomial, the smallest Bernstein coefficient on $[0,1]$ is positive.

| Minor order | $a$ | $b$ | Remaining degree | Smallest Bernstein coefficient |
|---:|---:|---:|---:|---:|
| 1 | 0 | 0 | 0 | $632/633$ |
| 2 | 0 | 1 | 1 | $26/211$ |
| 3 | 0 | 2 | 2 | $1/422$ |
| 4 | 0 | 3 | 7 | $1/121536$ |
| 5 | 1 | 4 | 13 | $79/1120075776$ |

The checker constructs the paths, counts the symmetric differences and computes all coefficients over the rationals. [Exact cell certificate](certify_flat_cell.py)

In the expected joint matrix of PR #167 replace the second penalty from below by $P/633$. Completing the intermediate square leaves the fine Hermitian form bounded below by
$$
m\|x\|^2+\tfrac12\|\nabla_Ux\|^2+\tfrac1{1900}\|Q_9x\|^2,
\qquad\frac{1/633}{3+1/633}=\frac1{1900}.
$$
The fine cell is the union of the $3^4$ first cells. Coherence identifies the composed transport with $Q_9$. The nine-site variance bound $\|x\|^2-\|Q_9x\|^2\le10\|\nabla_Ux\|^2$ gives a lower bound $(1/1900+m)\|x\|^2$. The completed square is at least $3\|y-Ax\|^2$ with $\|A\|\le1/\sqrt3$, whence $\|x\|^2+\|y\|^2\le(5/3)\|x\|^2+2\|y-Ax\|^2$. On $|m|\le1/2592$ the entire expected joint matrix has Hermitian part at least $173/2052000$ times the identity. Substituting $x=L_1^{-1}\sqrt3Q_1^\dagger y$ transfers that same lower bound to $\mathbb E(\operatorname{Re}L_2\mid U)$. [Nine-site variance and completion][variance]

**Arbitrary fixed fine field at Haar.** Write $h_z=1/(81k(z)!)$ for the intermediate site weight. Completing the intermediate square leaves the penalty $\sum_z\tau_z\|(Q_1x)_z\|^2$, with $\tau_z=h_z/(3+h_z)=1/(243k(z)!+1)$. In each fine three-cell the loss between $\sum_i\|x_i\|^2$ and $\|(Q_1x)_z\|^2$ is the variance of the site and path transports, summed with one unit per site. Test that variance against $x_{3z}$. Telescoping each length-$k$ path bounds its squared discrepancy by $k$ times its sum of squared covariant edge differences. The aggregate coefficients on edges at root distances $0,1,2,3$ are respectively $27,13/3,5/3,1$; they are enumerated in the exact certificate. Therefore the fine kinetic coefficient pays at most $(27/244)\|\nabla_Ux\|^2$ for all such losses. The estimate uses only unitarity, including seam signs.

For $a_i=\|x_i\|$ in each centered nine-cell let $\bar a$ be its mean. Then $\sum_i|a_i-\bar a|^2\le10\|\nabla_Ux\|^2$ after summing cells by the scalar nine-cell bound and the reverse triangle inequality. Every intermediate site has an equal number of fine children. Since $\sum_z1/k(z)!=27$, the average of $\tau_z$ is at least $1/732$. Using $a_i^2\ge\bar a^2/2-|a_i-\bar a|^2$ and $\tau_z\le1/244$, the residual fine form is at least $(m+1/1464)\|x\|^2$. Indeed the fluctuation coefficient is $(1/2-27/244)/10-1/244>1/1464$. The square and Schur argument above gives
$$
\mathbb E(\operatorname{Re}L_2\mid U)\ \ge\ \frac{47}{263520}I
\qquad (\beta=0,\ |m|\le1/2592).
$$
This also controls a finite interval of positive noise couplings on arbitrary $U$. There are $4\cdot2\cdot3^3=216$ internal bonds in one three-cell. For each fixed tag its marginal density on those bonds is at least $e^{-432\lambda}$ relative to product Haar since each normalized single-bond density is at least $e^{-2\lambda}$. This holds after mixing the tags. Each cell Gram form is positive, hence the averaged penalty dominates $sM(0)$, $s=e^{-432\lambda}$. The weights $sh_z/(3+sh_z)$ are between $s\tau_z$ and $1/244$. The preceding proof now gives $(3/5)(s/1464-1/2592)I$, which is positive for $0\le\lambda<\log(108/61)/432$. This estimate pays only the local 216-bond volume.

**Bloch fibers and scope.** For flat $U$, simultaneous diagonalization of commuting adjoint holonomies gives color twists $0,\pm2\theta_\mu$ for fundamental angles $\theta_\mu$, with an additional thermal $\pi$ in the time direction. Each final momentum $P$ has all 81 aliases $p_\ell=(P+2\pi\ell)/3$ for $\ell\in\{-1,0,1\}^4$. The unitary cell Fourier matrix has entries $e^{iv\cdot p_\ell}/9$. In each final momentum/color sector, the expected Hermitian part is the diagonal of the 81 Hermitian $D_1(p_\ell)$ parts plus the Fourier conjugate of $M(q)$. The first-step inverse on invertible momenta has a real scalar and a purely imaginary real linear combination of the Hermitian Clifford matrices, so the Hermitian part of $D_1$ is spin-scalar. At a zero mode of the original massless free matrix use $D_1=3I-3Q_1L_1^{-1}Q_1^\dagger$, continuous in mass. These are full $81\times81$ Hermitian fibers, each fourfold in spin. The full complex operator has $324$ spin/alias coordinates per color. A single noisy intermediate connection generally breaks this translation symmetry. [Original aliases and spinors][aliases] · [Full-fiber numerical replay](flat_bloch_pilot.py)

The B08 critical-mass criterion concerns the actual signed normalized Ward responses, their mass dependence and the common interacting trajectory. The mean matrix controls an outward conditional quadratic form. Averaging a source-bearing Pfaffian or a reciprocal matrix requires estimates on the actual inverse-free numerator, the signed denominator and their joint fluctuations; PR #167 already constructs a singular true-support realization on this mass interval. A second kernel conditioned at fixed final field, and the physical source/Pfaffian weights in the iterated block, change the law. The cluster and physical Ward estimates under that law remain open. [Integrated source identity and actual conditional law][physical] · [B08 criterion][milestone]

[pr]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4554ba9c48940114ffe0a37a03b298b3ee4cf39b/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md#L39-L85
[variance]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4554ba9c48940114ffe0a37a03b298b3ee4cf39b/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md#L415-L507
[physical]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4554ba9c48940114ffe0a37a03b298b3ee4cf39b/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md#L308-L369
[patch]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Patch.lean#L85-L180
[kernel]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean#L36-L73
[price]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Gauge/MatrixGroup.lean#L112-L145
[milestone]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4554ba9c48940114ffe0a37a03b298b3ee4cf39b/n1/milestones/catalog.md#b08

[aliases]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4554ba9c48940114ffe0a37a03b298b3ee4cf39b/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md#L184-L249
