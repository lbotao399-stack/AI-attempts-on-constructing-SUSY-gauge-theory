# Strict masked Pfaffian suppression in the number of bad coordinates

Keep the notation of [the original masked bad Schur correction](MASKED_BAD_PFAFFIAN_CONTRACTION.md). Take an orthogonal mask \(P_B\) and the actual finite-history Wilson lift \(L\) with \(\operatorname{Re}L\succeq-dI\). Suppose \(A=L+\lambda P_B\) has \(\operatorname{Re}A\succeq\eta I\) and \(\|A\|\le M\) uniformly on the family under consideration, and take \(\lambda>2d\). The charge matrix acts unitarily and preserves the bad coordinate space. Write \(Y=P_B A^{-1}P_B|_B\) and \(K=I_B-\lambda Y\), with \(r=\dim B\) even.

For \(u\in B\),
\[
 \operatorname{Re}\langle u,Yu\rangle
 =\langle A^{-1}u,\operatorname{Re}A\, A^{-1}u\rangle
 \ge\eta\|A^{-1}u\|^2
 \ge(\eta/M^2)\|u\|^2 .
\]
In particular \(\sigma_{\min}(Y)\ge\eta/M^2\). The sharper direction-specific bound \(\operatorname{Re}Y\succeq(\lambda-d)Y^\dagger Y\) from the actual mask gives
\[
 K^\dagger K
 =I-2\lambda\operatorname{Re}Y+\lambda^2Y^\dagger Y
 \preceq I-\lambda(\lambda-2d)Y^\dagger Y
 \preceq q^2 I .
\]
For example take \(q^2=1-\min\{1/2,\lambda(\lambda-2d)\eta^2/M^4\}<1\). It follows that the absolute charge-normalized oriented correction has modulus at most \(q^{r/2}\), and every undivided degree \(2k\) exterior coefficient in a unit orthonormal frame is at most \(q^{r/2-k}\), \(0\le k\le r/2\), in positive masked Pfaffian units. The latter follows by unitary skew congruence and complementary exterior power, including at Pfaffian zeros. This improves a volume-independent bound of one to exponential suppression in the number of masked site coordinates.

For an even split of the bad space that respects the charge matrix, the block-diagonal/cross interpolation used in the original proof is a convex combination of two unitarily conjugate matrices. Its norm is at most the same \(q\). In particular differentiation along that interpolation for \(2k\) marked coordinates, with \(k+1\le r/2\), bounds the derivative by a trace-norm multiple of \(q^{r/2-k-1}\), by contracting the skew derivative against the complementary coefficient with two more rows. This retains the original small off-diagonal kernel bound without paying an exponential rank loss. The estimate concerns absolute signed activities in positive masked units. It neither divides by \(K\) nor establishes a lower bound for the physical signed partition.
