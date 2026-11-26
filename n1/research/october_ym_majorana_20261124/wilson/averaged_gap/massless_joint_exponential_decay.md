# Exponential decay of the massless joint Green function

Use the fixed patches, genuine tags, $m=0$, $z_1=b\beta$ and physical running $\beta=4\log N/K$ of the [massless inverse-moment theorem](massless_joint_inverse_moments.md). For any two deterministic sets $S,T$ of fine or intermediate spinor slots, let $l$ be the minimum periodic graph distance between their supporting nine-cells. Let $P_S,P_T$ be the corresponding orthogonal projections. Under the normalized absolute joint law or its nonzero raw complementary comass laws, for every fixed $p>0$ and all sufficiently large $N$,
$$
\mathbb E\|P_T\mathcal L^{-1}P_S\|^p\le C_p e^{-c_p l}.
$$
The constants are uniform in the support sets and the source order of the law. The intermediate–intermediate block is $L_2^{-1}$. The charge matrix acts unitarily on each site, giving the corresponding estimate for the physical charge-skew propagator.

**Local forms and the full inverse.** Fix an integer $R\ge R_0$ once, and use the rectangles of $R$ to $2R$ nine-cells per direction in the [spectral count proof](logarithmic_joint_tail.md). A rectangle is defective if at least half of its nine-cells fail the original good-cell test. Let $P$ project onto all fine and intermediate slots in the other rectangles. On each configuration the massless fine half-gradient and both squared joint penalties are nonnegative. The good-rectangle estimate gives
$$
\operatorname{Re}\mathcal L\ge \alpha P,\qquad \alpha=a_0/R^2>0 .
$$
At mass zero $\|L_1^{-1}\|\le54$ and $\|Q_1\|\le1$. The exact Schur formula writes the joint inverse $G=\mathcal L^{-1}$ as
$$
G=
\begin{pmatrix}L_1^{-1}&0\\0&0\end{pmatrix}
+\binom{\sqrt3 L_1^{-1}Q_1^\dagger}{I}L_2^{-1}
\begin{pmatrix}\sqrt3 Q_1 L_1^{-1}&I\end{pmatrix}.
$$
In particular $\|G\|\le54+(1+3\cdot54^2)\|L_2^{-1}\|$, so its moments of every fixed positive order are bounded for sufficiently large $N$. Almost-sure invertibility also follows from the [fine-plaquette small-ball bound](massless_joint_inverse_moments.md).

**Propagation through good rectangles.** Give a face between two rectangles length one if both are good and zero otherwise. Within each rectangle give distance zero. Let $d$ be the shortest path length in these units from the rectangles that meet $S$ to those that meet $T$, and let $D$ be the diagonal multiplication by distance from the rectangles that meet $S$. The eight Wilson hops are the only joint terms that can cross a rectangle face. Hence, for $a=\log(1+\alpha/16)$,
$$
E=e^{aD}\mathcal L e^{-aD}-\mathcal L=PEP,
\qquad \|E\|\le8(e^a-1)=\alpha/2 .
$$
Here the equality uses the zero length of each face touching a defective rectangle. The [temporal fugacity estimate](../signed_window/spatial_gap_temporal_fugacity.md) uses the corresponding restriction to good–good temporal bonds for a Wilson time twist.

For any vector $v$ supported on the range of $P$, put $w=Gv$. The form bound gives
$$
\alpha\|Pw\|^2\le\operatorname{Re}\langle w,\mathcal Lw\rangle
=\operatorname{Re}\langle Pw,v\rangle\le\|Pw\|\|v\|,
\qquad \|PGP\|\le1/\alpha .
$$
The operator $I+E(PGP)$ on the range of $P$ therefore has inverse norm at most two. The finite matrix inverse identity yields
$$
(\mathcal L+E)^{-1}=G-GP[I+E(PGP)]^{-1}EPG .
$$
By the support of the source and target, on every invertible realization
$$
\|P_TGP_S\|\le e^{-ad}\big(\|G\|+\alpha\|G\|^2\big).            \tag{1}
$$

**A cheap path is rare.** For a specified rectangle the deterministic comparison of [the genuine tag sum and the local Haar integrals](logarithmic_joint_sign.md) bounds its defect probability by $q=e^{-c\beta R^4}$ for the half-cell event. The [defect estimate](logarithmic_joint_tail.md) holds also when multiplied by any nonnegative function measurable outside the rectangle and its enlarged surgery collar. Indeed the comparison is made with those fine and intermediate links and unaffected tag variables fixed, and integrates the variable intermediate links before summing the affected tag probabilities. With $R$ and the patch fixed the collars have bounded diameter and each can meet at most $J-1$ other collars, for a fixed positive integer $J$. Disjoint collars leave one another's defect tests fixed. For any specified $k$ rectangles greedily retain at least $k/J$ with disjoint collars, and apply the conditional bound successively. The probability that all $k$ are defective is at most $q^{k/J}$.

For $l\ge32R$ a path joining the two supporting rectangles must have at least $l/(16R)$ faces. In fact an $n$-face path joins some supporting nine-cells by a walk of at most $8R(n+1)$ steps, using each rectangle's diameter at most $4(2R-1)$ and one step per face. If $d<l/(64R)$, delete loops from a shortest path. Its remaining $n$ faces form a simple path with fewer than $n/4$ good–good crossings. Every other face touches a defective rectangle, and each visited rectangle accounts for at most two path faces. At least $n/4$ distinct visited rectangles must therefore be defective. There are at most $N^4 8^n$ choices for an $n$-face path on the four-dimensional periodic rectangle graph, and at most $2^{n+1}$ choices of a defective subset along it. Thus
$$
\mathbb P\{d<l/(64R)\}
\le 2N^4\sum_{\substack{n\ge l/(16R)\\\mathrm{path\ lengths}}}
16^n\exp[-c\beta R^4 n/(4J)] .
$$
For sufficiently large $N$, sum this geometric series to bound the right side by $C N^4e^{-c'\beta l}$, with $c'>0$ depending on $R$ and the patch. Because $N^4=e^{K\beta}$, choosing a fixed $l_0\ge32R$ with $c'l_0\ge 2K$ bounds it by $C e^{-c'\beta l/2}$ throughout $l\ge l_0$. This argument uses the conditional single-rectangle estimate for separated tests. It requires no independence between neighboring defects.

On $d\ge l/(64R)$ apply (1) and the uniform joint inverse moments through order $2p$. On $d<l/(64R)$ apply Cauchy–Schwarz to $\|G\|^p$ and the probability bound. The resulting two exponentials imply the stated estimate for $l\ge l_0$. For $l<l_0$ enlarge $C_p$ by a fixed factor and use the uniform $p$th operator moment.

**Fixed stiffness and two local sources.** At any fixed sufficiently large $\beta$ the same exponential estimate holds if each of $S,T$ lies in a single nine-cell, uniformly in the selected cells and all sufficiently large $N$. To see this, for $q\ge2$ use the order-$q$ Schatten norm (the counting $\ell^q$ norm of the singular values). The Schur formula, the triangle inequality and the operator-norm bounds on its three outside factors give
$$
\operatorname{Tr}|G|^q
\le 2^{q-1}\left[12N^4\,54^q+
(1+3\cdot54^2)^q\operatorname{Tr}|L_2^{-1}|^q\right],
\qquad |G|=(G^\dagger G)^{1/2}.
$$
The [unclipped normalized density bound](massless_joint_inverse_moments.md) bounds the expectation of the right side after division by the number of nine-cells $(N/9)^4$. Each of the normalized comass laws is invariant under translations through whole nine-cells, with a unitary transport of any displaced thermal seam. This follows from covariance of the original gauge and joint matrix factors and unitary invariance of the full comass. If $P_C$ projects onto the joint slots of one nine-cell $C$, the expectation of $\operatorname{Tr}(P_C|G|^q P_C)$ is therefore the mean full trace per nine-cell. For a unit vector in this cell, scalar Jensen applied to its spectral measure of $G^\dagger G$ bounds the $q$th power of its image norm by its quadratic form in $|G|^q$. In particular
$$
\mathbb E\|GP_C\|^q\le\mathbb E\operatorname{Tr}(P_C|G|^q P_C)\le C_q .
$$
Using $GG^\dagger$ yields the same bound for $\|P_C G\|$. All these bounds concern sufficiently large $N$ for each fixed $q$.

Keeping the endpoint projections in the inverse identity yields the localized version of (1),
$$
\|P_TGP_S\|\le e^{-ad}
\left(\|P_TGP_S\|+\alpha\|P_TG\|\,\|GP_S\|\right).
$$
The source meets just one rectangle, so the cheap-path count has no $N^4$ initial factor. Taking the fixed $\beta$ sufficiently large for the geometric sum then gives $\mathbb P\{d<l/(64R)\}\le C e^{-c'\beta l}$ when $l\ge32R$. On the complementary event the localized inverse identity and the endpoint moments bound the $p$th moment by $C_p e^{-pal/(64R)}$. On the cheap-path event apply Cauchy–Schwarz to $\|GP_S\|^p$. Taking the endpoint exponent $q\ge\max(2,2p)$ controls the product by Hölder and both event estimates. This proves exponential decay for the single-cell matrix elements at fixed stiffness.
