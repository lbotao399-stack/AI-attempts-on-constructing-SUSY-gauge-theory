# A bad cell with a good face-neighbor can be eliminated

Use the original fields, tags, mass cap and nine-cell test of the [bad-center reduction](rare_centers.md). Call a bad cell *deep* if every cell sharing a face with it is bad. Then all zeros and the oriented joint sign reduce to twelve intermediate coordinates per deep cell. If there are no deep cells, the normalized joint Pfaffian is positive. The number of singular values of $L_2$ at or below $1/4608$, and the number of eigenvalues of $\operatorname{Re}L_2$ at or below that threshold, each obey the same count.

**Proof.** Call a bad cell with a good face-neighbor a fringe cell and choose one such good neighbor for each fringe cell. Denote the fine spinor norms on fringe and good cells by $X_f,X_g$ and their intermediate norms by $Y_f,Y_g$. Match each fringe fine site to the site at the same offset in the chosen good cell, using nine straight fine edges. A given good site is an endpoint at most eight times. At a face the nine translated paths use each crossing edge nine times. At an internal edge between offsets $t$ and $t+1$ on a nine-site line, $0\le t\le7$, the two possible directions of approach have multiplicities $8-t$ and $t+1$. Edges of different axial directions are distinct. Thus no fine edge is counted more than nine times. Unitary transport, including the thermal seam, preserves the spinor norm.

Let $W$ be half the sum of squared covariant differences on internal good and fringe edges and the selected parent faces. Cauchy–Schwarz along the paths costs nine, giving
$$
X_f\le\sqrt8\,X_g+9\sqrt{2W},\qquad
X_f^2\le16X_g^2+324W.
$$
On this union write $B=\|Q_1x-\sqrt3\,y\|$ for the norm of the first block residual. Give half of each internal good-cell joint form to the good-cell estimate with $c=121997/4104000$. Retain at least half the kinetic and first residual terms everywhere on the union. For $m\ge-1/2592$ the remaining negative fine term costs at most $(X_g^2/2+X_f^2)/2592$. The resulting joint form is bounded below by
$$
\left(\frac c2-\frac{33}{2\cdot2592}\right)X_g^2+
\left(\frac12-\frac{324}{2592}\right)W+
\frac12B^2+\frac c2Y_g^2
=\frac{23249}{2736000}X_g^2+\frac38 W+\frac12 B^2+\frac c2Y_g^2 .
$$
Since $Q_1$ acts inside individual fine three-cells and is contractive, $\sqrt3\,Y_f\le X_f+B$. Consequently
$$
X_g^2+X_f^2+Y_g^2+Y_f^2
\le \frac{83}{3}X_g^2+540W+\frac23B^2+Y_g^2 .
$$
Subtract $1/3456$ times this bound from the preceding lower form. The four coefficient differences in the order $X_g^2,W,B^2,Y_g^2$ are
$$
\frac{3029}{6156000},\qquad \frac7{32},\qquad
\frac{2591}{5184},\qquad\frac{19937}{1368000}.
$$
All are positive. On each deep cell remove its intermediate center and apply the [punctured-cell certificate](anchor_complement.md). Its local joint bound is $1/17568$, and its form strictly exceeds $Y^2/4608$ when the intermediate cell norm $Y$ is nonzero. Restore the discarded nonnegative fine bonds and use the original Schur substitution. The resulting intermediate compression has Hermitian part strictly above $I/4608$. Accretive Gaussian elimination, the rank bounds and the source contacts now follow exactly as in the bad-center proof with only the deep centers retained.

If instead every intermediate site in a deep cell is retained for the final Schur step, the eliminated fine-only form on that cell has gap $5135/127008>1/3456$. The full joint complement has gap at least $1/3456$. In the [weighted doubled equations](rare_localization.md), take $c=1/3456$, $h=1/4608$ and measure distance from the deep cells. Their difference is $1/13824$. The complete low left and right singular spaces, including the fine lifts, therefore obey the same uniform exponential spatial estimate. The real-part spectral projector has the corresponding one-sided semigroup estimate in the review.

Under the translation-invariant positive law let $p_{\rm deep}$ be the probability that one specified cell is deep. The expected low-mode fraction is at most $p_{\rm deep}/81$. On tori with eight distinct face-neighbors a negative sign requires at least nine bad cells. Hence its probability is at most $\min(1,V_2p_{\rm deep},V_2p_{\rm bad}/9)$ for $V_2$ final cells. Estimating the joint nine-cell event on the physical trajectory remains open.

[Independent AI scope review](deep_bad_review.md)
