# The physical pure SU(2) Wilson pressure at two weak-coupling stiffnesses

OpenAI Codex for Li Botao. For the original probability-Haar pure $SU(2)$ Wilson partition $Z_{\rm g}(x,x)$ on the periodic four-torus of $V=N^4$ sites, the plaquette coefficient $x$ multiplies $1-\operatorname{tr}_{\bf2}U_P/2$. If $\beta\to\infty$ and $N\ge2\lceil(\log\beta)^2\rceil$, then for every fixed $\lambda>0$,
$$
 \frac1V\log\frac{Z_{\rm g}(\lambda\beta,\lambda\beta)}
                         {Z_{\rm g}(\beta,\beta)}
              =-\frac92\log\lambda+o(1).                           \tag{1}
$$
The error tends to zero uniformly for $\lambda$ in any compact subinterval of $(0,\infty)$. This includes $\beta=4\log N/K$ for fixed $K>0$. Chatterjee's Theorem 2.1 gives an absolute weak-coupling free energy on open boxes for $U(n)$, using its full $n^2$-dimensional Lie algebra and the associated Haar density. The proof below compares two stiffnesses directly on the periodic $SU(2)$ torus. Its open-box axial gauge and Gaussian comparison use the same small-box strategy as Sections 9–17 of that work. [Chatterjee, Theorem 2.1 and Sections 9–17](https://arxiv.org/abs/1602.01222)

## Exact open-box Gaussian

Put $b=\lceil(\log\beta)^2\rceil$. Divide every period into disjoint site intervals of lengths from $b$ to $2b$ by distributing the remainder evenly among $\lfloor N/b\rfloor$ intervals. Their products are boxes $Q$ with $v_Q$ sites, $b^4\le v_Q\le16b^4$. In each box fix an open sorted-coordinate path tree to identity, leaving
$$
 r_Q=\#\{\text{internal positive links in }Q\}-v_Q+1
                =3v_Q+O(b^3)
$$
independent internal Haar links. The transformation can be performed on all these disjoint trees at once: the removed tree variables integrate to one, and left and right endpoint translations preserve independent Haar on every inter-box link given the tree variables. The number of inter-box links, plaquettes meeting two boxes, and internal links touching box boundaries are each at most $CV/b$.

For a real link coordinate $A$ on this tree section extend it by zero on tree edges, and write $dA$ for its oriented additive plaquette sums. Every remaining edge followed by the inverse two tree legs forms a closed coordinate word of length at most $Cb$. Sorting it inserts at most $Cb^2$ elementary internal plaquettes with multiplicity; all swaps can be chosen in the rectangle between the original ordered root path, its final unit edge and the ordered path to the endpoint. The linear filling gives
$$
 \max_e|A_e|\le Cb^2\max_P|(dA)_P|.
$$
The same filling by ordered conjugates and the triangle inequality for unit quaternion chords give $\max_e|U_e-I|\le Cb^2\max_P|U_P-I|$ for the true nonlinear links. Hence the scalar real matrix $M_Q=d^T d$ on the $r_Q$ free coordinates has
$$
                   c b^{-8}I\le M_Q\le C I .                      \tag{2}
$$
For the lower bound square the maximum estimate and sum over at most $Cv_Q$ edges; the upper bound follows from bounded incidence degree.

In the actual exponential coordinate $U=\exp(iA\cdot\sigma)$, the group Haar density on $|A|<\pi$ is $(2\pi^2)^{-1}(\sin|A|/|A|)^2\,d^3 A$. On $\max_e |A_e|\le R\le1/8$ the four-factor plaquette product and Taylor's theorem give
$$
 \left|E_Q-\tfrac12\sum_{P\;{\rm internal}}|(dA)_P|^2\right|
                    \le C v_Q R^3 .
$$
Indeed the scalar quadratic term in the four ordered unit quaternions is minus one half the square of the signed sum; the remainder is uniformly cubic since there are only four factors. The logarithmic Haar-density error relative to its value at zero is at most $Cv_QR^2$. In scaled coordinates $X_e=\sqrt{x}\,A_e$ the complete linear Gaussian integral with the original leading Haar normalization is
$$
 G_Q(x)=(2\pi^2)^{-r_Q}x^{-3r_Q/2}
                   (2\pi)^{3r_Q/2}(\det M_Q)^{-3/2}.              \tag{3}
$$

## Upper comparison

For $x=\beta$ and $x=\lambda\beta$, drop the nonnegative inter-box plaquette energies, so the partition is bounded by the product of the open-box partitions. In each box restrict first to $xE_Q\le Dv_Q\log\beta$, where $D$ is a sufficiently large universal constant. The complementary contribution is at most $\exp[-D v_Q\log\beta]$ by unit Haar mass. Since $r_Q\le4v_Q$ and the largest eigenvalue in (2) is bounded, (3) is at least $\exp[-7v_Q\log\beta]$ for all sufficiently large $\beta$, locally uniformly in $\lambda$. Choose $D>9$.

On the retained region the nonlinear filling and $|U_P-I|^2=2(1-\operatorname{tr}_{\bf2}U_P/2)$ bound every free coordinate by $R=C_\lambda b^4\sqrt{\log\beta/\beta}$ after taking its principal logarithm. Thus $xR^3+R^2\to0$. Replacing the action and Haar measure by the Gaussian introduces at most $o(v_Q)$ in its log upper bound, uniformly in the boxes. Enlarging the Gaussian domain to all coordinates and adding the tail gives
$$
              \log Z_{\rm g}(x,x)\le\sum_Q\log G_Q(x)+o(V).        \tag{4}
$$

## Lower comparison on the same open-box matrices

For the Gaussian of (3), clamp every free internal boundary edge to the scaled unit ball $|X_e|\le1$. There are at most $Cb^3$ such edges per box. Their joint Gaussian covariance is a principal submatrix of $M_Q^{-1}\otimes I_3$. By (2) its eigenvalues lie in $[c,Cb^8]$. Integrating the marginal Gaussian density on the product of unit balls therefore gives probability at least $\exp[-Cb^3\log b]$: the inverse covariance contributes at most $Cb^3$ in the exponent there, and the determinant costs at most $Cb^3\log b$. Independently of this clamp, the probability of any scaled coordinate having magnitude above $b^7$ is at most $Cb^4\exp[-c b^6]$ by the same upper variance. Subtracting that unconditional tail leaves probability at least half the boundary lower bound for large $b$. No conditional interior covariance estimate is needed.

In this restricted Gaussian region $R=b^7/\sqrt{x}$ gives $xR^3+R^2\to0$. The physical internal integral is therefore at least $G_Q(x)\exp[-o(v_Q)-Cb^3\log b]$. Clamp every independent inter-box link to the fundamental chord ball of radius $x^{-1/2}$ about identity, costing at most $C(V/b)\log\beta$ in the negative log. Every edge of a plaquette crossing the partition is either inter-box or an internal edge on a box boundary. Its chord from identity is at most $C/\sqrt{x}$ by these restrictions and the tree constraints. Thus restoring every such original plaquette costs at most $CV/b$ in the negative log. Summing gives
$$
 \log Z_{\rm g}(x,x)\ge\sum_Q\log G_Q(x)
      -o(V)-CV(\log b+\log\beta)/b
                 =\sum_Q\log G_Q(x)-o(V).                         \tag{5}
$$
Use precisely the same rectangles and trees at the two stiffnesses. Their Gaussian determinants and Haar constants in (3) cancel exactly upon subtraction. Since $\sum_Qr_Q=3V+O(V/b)$, (4)–(5) prove (1). No infinite-volume determinant value or uniformity of a full interacting fluctuation determinant is assumed.

## Separate plaquette coefficients

Give each actual plaquette a positive multiplier in a fixed interval $[c_*,C_*]$ and keep the common coefficient $\beta$. In box $Q$ write $\Lambda_Q$ for the diagonal matrix of its internal multipliers. The same proof replaces $M_Q$ by $d^T\Lambda_Q d$: (2) changes by fixed factors, all Taylor errors and cross-plaquette costs change by fixed factors, and the low-energy filling upper bound uses $c_*$. Thus the physical log ratio to field of all unit multipliers is
$$
 -\frac32\sum_Q\log\det\!\left[
 M_Q^{-1/2}d^T\Lambda_Q d M_Q^{-1/2}\right]+o(V),
$$
uniformly in the allowed multipliers. In particular take $1+s$ on specified coordinate-plane orientations and one on the other orientations, for $|s|\le1/2$. If $P_Q$ selects the marked faces inside $Q$, the matrix inside this determinant is $I+sA_Q$ with $A_Q=M_Q^{-1/2}d^TP_QdM_Q^{-1/2}$ satisfying $0\le A_Q\le I$. Uniformly,
$$
 \log\det(I+sA_Q)=s\operatorname{Tr}A_Q+O(r_Qs^2),\qquad
 \operatorname{Tr}A_Q=\operatorname{Tr}(P_Q\Pi_Q),
 \quad \Pi_Q=d(d^Td)^{-1}d^T .
$$
Here $\Pi_Q$ is orthogonal projection on all exact open-box plaquette arrays. Its image is independent of the chosen tree section, since each link array can be gauge-shifted onto that section without changing its curl. Use the identical ordered list of interval lengths for every coordinate axis. Coordinate permutations permute the full box collection and carry these curl images and face projectors to the permuted plane labels. Summing over the boxes, each of the six single-plane traces therefore contributes exactly $\sum_Qr_Q/6$. The three spatial orientations jointly contribute $\sum_Qr_Q/2$. Consequently the spatial-only log ratio divided by $V$ is $-9s/4+O(s^2)+o(1)$, and the corresponding one-plane coefficient is $-3s/4$. For the pure measure the near-zero derivative also converges to these coefficients by convexity of the true log Laplace transform and the fixed-$s$ two-sided comparison. The Gaussian expansion is uniform in $N$, so $s$ is sent to zero after refinement.
