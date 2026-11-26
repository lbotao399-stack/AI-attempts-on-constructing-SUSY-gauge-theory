# Independent AI scope review of the reduction to deep bad cells

Human operator Li Botao. Independent reviewer OpenAI Codex, 26 November 2026. Wilson–Majorana B08. The original matrices are those of [PR167][pr]. The good-cell condition and anchor certificate are the ones in [the two-threshold review][reduction] and [the complement proof][anchor].

**Verdict.** Call a bad nine-cell fringe if at least one neighboring nine-cell sharing a face is good, and deep otherwise. At every admissible link and tag configuration, all fine spins and all intermediate spins except those at the centers of deep cells have a joint gap of at least $1/17568$. Compression of the second Schur matrix to the same intermediate subspace has Hermitian part strictly above $1/4608$. The stronger joint gap $1/3456$ holds after removing *all* intermediate sites of the deep cells while keeping all original fine spins. This last estimate gives exponential localization of the complete left and right singular subspaces for $s\le 1/4608$ near the union of deep cells.

**Nine bonds and eight copies.** For each fringe cell choose any one good face neighbor as parent (choose the orientation in a periodic tie). Match all fine sites to the same offsets of that parent by nine straight fine steps. At a fixed point of the three transverse coordinates, label fine positions in the parent by $j=0,\dots,8$. Its bond $t\to t+1$, $0\le t<8$, can be used by $8-t$ paths arriving from the negative direction and $t+1$ paths arriving from the positive direction. Their combined multiplicity is at most nine even if both neighbors use the same parent. Each fringe is the source of only one registration, so its internal edges have multiplicity at most nine as well. Any crossed parent face has nine paths on its one fine bond of this line. Paths in different axes use different fine bonds. There are at most eight endpoint copies of each good fine site. The proof works across the gauge and thermal seams because its covariant path differences use the original unitaries.

Let $X_g,X_f$ be the norms of the fine spinors on good and fringe cells respectively. Let $W$ be the fine half-energy on their internal bonds and the selected fringe–parent interfaces. Corresponding intermediate norms are $Y_g,Y_f$. Cauchy–Schwarz along the nine-step path, followed by the multiplicity bound, gives squared difference cost at most $9\cdot9\cdot 2W$. Applying the triangle inequality to the vector of all matched pairs and using the endpoint count gives
$$
X_f\le\sqrt8 X_g+9\sqrt{2W},\qquad X_f^2\le16X_g^2+324W .
$$
The interior energy of each deep cell is reserved for its separate bound. Its interface bonds, and any unused bonds between other cells, can be discarded.

**Mass and norm accounting.** Write $c=121997/4104000$ for the sampled good-cell joint lower constant, $B=\|(Q_1x-\sqrt3y)_{g\cup f}\|$ for the first-row penalty restricted to the good and fringe parent outputs, and $J_{\rm near}$ for their joint Hermitian form including the selected interfaces. On good cells retain half the lower bound $c$ and half the original form. On fringe cells retain the negative fine mass at full strength and at least half of each nonnegative fine kinetic and first-row term. Retain at least half of the selected interface energy. Thus on $|m|\le1/2592$,
$$
J_{\rm near}\ge \frac c2(X_g^2+Y_g^2)+\frac12(W+B^2)
-\frac{X_g^2/2+X_f^2}{2592}
\ge \frac{23249}{2736000}X_g^2+\frac38 W+
\frac12B^2+\frac{121997}{8208000}Y_g^2 .
$$
The contraction bound on $Q_1$ restricted to the fringe cells gives
$$
3Y_f^2\le2B^2+2X_f^2\le 2B^2+32X_g^2+648W .
$$
Consequently the squared joint norm on the near region is at most
$$
(83/3)X_g^2+540W+Y_g^2+(2/3)B^2 .
$$
Subtract $1/3456$ times this last expression from the preceding lower bound. Its four coefficients, in the order $X_g^2,W,Y_g^2,B^2$, are exactly
$$
3029/6156000,\qquad7/32,\qquad19937/1368000,\qquad2591/5184.
$$
They are strictly positive. Whenever the near joint spins are nonzero, at least one of these controlling quantities is nonzero. This proves the strict $1/3456$ near joint gap including when the fringe is empty. If the good cells are empty the near space is empty.

On each deep cell put the intermediate center to zero. The existing local anchor certificate gives a joint lower bound $1/17568$ and, separately, a local lower bound strictly greater than $\|y\|^2/4608$ when its intermediate field is nonzero. The near result exceeds both constants. Summing all the boxes and substituting the true first-Schur solution $x=\sqrt3 L_1^{-1}Q_1^\dagger y$ gives the asserted global compression bound. The positive charge-normalized eliminated Pfaffians follow by the existing accretive homotopies. The exact surviving Schur operator has twelve spin-color coordinates per deep center; its kernel reconstructs the full zero modes and its normalized Pfaffian carries the full joint sign. Its degree in its own skew matrix entries is six times the number of deep cells. External Gaussian source contacts from elimination are retained. For the original $L_2$, the singular values at or below $1/4608$ and eigenvalues of $\operatorname{Re}L_2$ at or below this threshold each number at most twelve times the number of deep cells. The same conclusions hold on the adjoint side. With no deep cells the full joint operator is accretive above $1/3456$, so its normalized Pfaffian is positive.

**Complete low subspaces.** If all intermediate components in deep cells are deleted, their retained fine form is at least $(2/49-1/2592)\|x\|^2$, from the first-cell variance, above $1/3456$. The full deleted joint compression therefore has Hermitian part at least $c'=1/3456$, with uniform coupling only in the same or face-adjacent nine-cells. For $h'=1/4608$ the margin $c'-h'=1/13824$ is positive. The [doubled singular-subspace proof][loc] then applies directly with $a=\log(1+1/221184)$ and distance to the **union of deep cells**. Its forcing is supported on fine slots of deep cells and has norm at most $\sqrt3$ times the removed intermediate-coordinate norm. For the entire doubled low space the corresponding Sylvester operator has a uniform weighted inverse bound $2/(c'-h')$. The center reduction controls dimension, while this localization estimate uses all intermediate components in the deep cells as its forcing. The earlier Hermitian-window proof requiring a lower spectral floor in $[-h',h']$ should not be imported unchanged: for negative $m$ its available floor $3m/(1+m)$ can lie below $-h'$. The singular-window conclusion requires no such floor. A one-sided semigroup argument supplies the corresponding Hermitian conclusion as well. Put $H=\operatorname{Re}L_2$, let $H_G$ be its restriction as a compression to intermediate sites outside the deep cells, and $S$ its restriction as an operator to the spectral subspace for $(-\infty,h']$. Then $H_G\ge c'I$ and $S\le h'I$. The weighted perturbation of $H_G$ can be made at most $(c'-h')/2$ by the fine-resolvent estimate in the earlier localization review; the weighted forcing from deep components is uniformly bounded there. For the Sylvester equation $H_G X-XS=F$, integrate $e^{-tH_G}F e^{tS}$ over $0\le t<\infty$. After weight conjugation the left semigroup has norm at most $e^{-t(c'+h')/2}$ by its accretive Hermitian part, and the right has norm at most $e^{th'}$. This gives the same factor $2/(c'-h')$ without any constraint on the magnitude of a negative eigenvalue. For each low vector $v$, $\langle v,Hv\rangle\le h'\|v\|^2$ and $\langle v_G,Hv_G\rangle\ge c'\|v_G\|^2$ show $(c'-h')\|v\|\le(2\|H\|+c')\|v_B\|$, bounding its full norm by its own intermediate norm on the deep cells.

The proof does not need a translation-covariant tie-breaking rule for choosing parents; all estimates are uniform over the choice. The deep set itself is translation covariant. Thus for the integrated translation-invariant positive law the expected relative low-singular count is at most $p_{\rm deep}/81$, where $p_{\rm deep}$ is the probability that the fixed cell and all eight face neighbors are bad. The available one-cell probability gives $p_{\rm deep}\le p_{\rm bad}$. It gives no power improvement without information on correlations. When the eight neighbors are distinct, negativity of the full joint sign requires at least nine bad cells. A finite-volume upper bound is $\min\{1,V_2p_{\rm deep},V_2p_{\rm bad}/9\}$ for $V_2$ final cells under the stated positive law.

This independent analytic AI review replayed the rational inequalities and checked the path incidence, local Schur reductions and constants without cluster use or external posting. The signed Ward normalization remains open.

[pr]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4554ba9c48940114ffe0a37a03b298b3ee4cf39b/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md
[anchor]: anchor_complement_review.md
[reduction]: rare_center_reduction_review.md
[loc]: rare_localization_review.md
