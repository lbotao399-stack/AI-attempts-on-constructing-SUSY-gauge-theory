# Uniform second-step gap at the tested October noise stiffness

Issue 149, Wilson–Majorana B08, and October recovery issue 112. Li Botao, human operator. OpenAI Codex, calculation. Starting from `9e265c62664be6b668f73458533a6ffb99ff72e4`, take the original two ratio-three blocks and any compatible torus. For every fine field $U$ and $-1/2592\le m\le0$, the conditional Hermitian part of the second fermion operator satisfies
$$
 \mathbb E[\operatorname{Re}L_2\mid U]\succeq s I .
$$
The expectation uses the original normalized first outgoing October gauge kernel. The following values of $s$ apply at every stiffness $z$ up to the displayed upper endpoint, inclusive.

| $z$ at most | $91/25$ | $37/10$ | $4$ | $89/20$ |
|---|---:|---:|---:|---:|
| Uniform lower bound $s$ | $1/3200$ | $1/3650$ | $1/6000$ | $1/80000$ |

**Intermediate shells.** Within one final cell first condition on the shared October site frames. The exact covariance formula for the 81 shortest-path averages gives
$$
 G_U\succeq \tfrac1{81}(I-L)^{-T}\operatorname{diag}(d_k I)(I-L)^{-1}
$$
before averaging those frames. Here $k$ counts nonzero coordinates of an intermediate site, giving shell sizes $n_k=(1,8,24,32,16)$. Each block of $L$ from a child of depth $k$ to a parent is its oriented bond mean divided by $k$, with norm at most $b/k$ for $b=I_3(z)/I_1(z)$, extended by $b=0$ at zero. With $q=1-b^2$, the available innovation bounds are
$$
 (d_0,d_1,d_2,d_3,d_4)=
 (1,q,q/2,q(1-b^4)/6,\ q\max\{q,1-2b^4-3b^6\}/24).
$$
For the last improvement expand the Gram of an average over six paths to a three-axis endpoint. Given one permutation, two others share one edge and three have no shared edge. Condition on shared edges and integrate each unshared edge once. The two norms are bounded by $b^4$ and $b^6$, so the Gram dominates $(1-2b^4-3b^6)I/6$. Use also the original lower bound $qI/6$ and the final-edge innovation factor $q/4$. This calculation permits arbitrary predictor mixtures and preserves every shared frame. [Path integration](cell_innovations.md) · [Innovation floors](cell_innovations_review.md)

For the strictly positive shell weights $h=(7,51,29,11,2)$ put $c_k=(h_k+b h_{k-1})/d_k$, taking $h_{-1}=0$ and $c_5=0$. The norm of each block of the inverse of the displayed lower bound is majorized by the corresponding entry of the nonnegative scalar matrix $81(I+|L|)\operatorname{diag}(d_k^{-1})(I+|L|)^T$, where $|L|$ has entries $b/k$ on the same incidences. Its row at shell $k$ applied to $h$ equals $81[c_k+2(4-k)b c_{k+1}/(k+1)]$: a site has $k$ parents and $2(4-k)$ children. For a symmetric nonnegative matrix, $2u_v u_w\le h_w u_v^2/h_v+h_v u_w^2/h_w$ bounds its quadratic form by its weighted diagonal row sums. Apply this to the vector of block norms and invert. Thus
$$
 G_U\succeq\operatorname{diag}(g_k I),\qquad
 g_k=\frac{h_k}{81[c_k+2(4-k)b c_{k+1}/(k+1)]}.
$$
The right side is independent of the shared frames. It remains valid after their original averaging. Replacing $b$ by an upper bound throughout gives valid lower shell constants since each $d_k$ decreases with $b$. The adjoint multiplier increases with $z$: under the folded quaternion law $a=|\operatorname{Re}u|$ the tilted Haar density is proportional to $\cosh(za)$, and $b$ is the expectation of $(4a^2-1)/3$. Its derivative is the covariance of this increasing function with $a\tanh(za)$, which is nonnegative.

**Fine kinetic energy.** In the [original Neumann joint form](neumann_gap_patch.md) subtract $s\|y\|^2$ from the intermediate term, and complete the intermediate square at each site. If $3+g_k-s>0$ the remaining potential on $(Q_1x)_v$ is $\tau_k=(g_k-s)/(3+g_k-s)$. The internal three-cell variance loss $\sum_{i\text{ in the cell}}\|x_i\|^2-\|(Q_1x)_v\|^2$ lies between zero and $49W_v/2$, where $W_v$ is its Neumann Wilson half-Laplacian energy. Summing leaves at least $1-(49/2)\max_k(\tau_k)_+$ of the fine kinetic energy on a nine-cell, since the disjoint $W_v$ sum to at most that energy. Each fine site carries its parent's potential. [Path variance proof](anchor_complement.md)

The reverse triangle inequality reduces the remaining kinetic form to the scalar half-Laplacian on the magnitudes $\|x_i\|$. The normalized constant has potential mean $\bar\tau=\sum_{k\;\mathrm{shells}} n_k\tau_k/81$ and variance $\sum_{k\;\mathrm{shells}} n_k(\tau_k-\bar\tau)^2/81$. On its orthogonal complement the unweighted nine-cell Neumann kinetic floor is $1-\cos(\pi/9)>3/50$ by the discrete cosine basis. For instance, the increasing polynomial $v^2/2-v^4/24$ on $[0,1]$ at $v=3.14/9$ already exceeds $3/50$. By min–max the second scalar eigenvalue is at least
$$
 e_2=\tfrac3{50}[1-(49/2)\max_k(\tau_k)_+]+\min_k\tau_k .
$$
For $e_2>\bar\tau$, the constant trial vector gives the ground floor $\bar\tau-\operatorname{Var}(\tau)/(e_2-\bar\tau)$. Indeed the scalar operator with ground energy $e_1$ obeys $(H-e_1)(H-e_2)\succeq0$; evaluation in the constant gives this inequality. The four rational checks give strictly positive values after adding $m=-1/2592$. Consequently the original joint form dominates $s\|y\|^2$ throughout the cap. The [physical Schur substitution](neumann_gap_patch.md) returns the claimed bound, retaining the fine Dirac inverse and spin seam. [Rational Bessel, shell, and fine-potential checks](check_full_cap_noise_gap.py)

This proves a volume-independent gap at the test stiffness even when the fine input is arbitrary. At the running negative mass it applies once that mass lies in the displayed cap. A $1/72$ floor, growing outgoing stiffnesses, and the integrated Ward numerator sign have separate hypotheses.
