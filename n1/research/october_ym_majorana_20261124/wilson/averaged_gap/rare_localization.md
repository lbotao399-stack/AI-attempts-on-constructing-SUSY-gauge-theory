# Spatial concentration of the low singular subspaces

Keep the sampled fields, tags and bad nine-cells $\mathcal B$ of the [two-threshold reduction](rare_centers.md). Set $h=1/72$ and use its good-cell constant $c=121997/4104000$. For any unit vector in the full left or right singular subspace of $L_2$ at singular values at most $h$, the norm outside graph distance $r-1$ from $\mathcal B$, including its fine lift, is at most
$$
\frac{2\sqrt3}{c-h}e^{-ar},\qquad
a=\log\bigl(1+(c-h)/16\bigr),\qquad r\ge1 .
$$
Distance counts steps between face-adjacent nine-cells on the torus. If $\mathcal B$ is empty the low space is zero.

**Proof.** Delete every intermediate site in a bad cell from the original joint matrix and keep all fine sites. The resulting compression $J$ has $\operatorname{Re}J\ge cI$. In the right and left copies of the retained space form the selfadjoint matrix
$$
A=\begin{pmatrix}0&J^\dagger\\J&0\end{pmatrix}.
$$
Its least singular value is at least $c$. Write $P$ for projection onto the intermediate slots in both copies. For any nonempty set of cells let $W$ multiply each cell at distance $d$ from that set by $e^{ad}$. The only intercell terms are the eight oriented fine Wilson hops, each a partial shift with a unitary link transport and a norm-one spin projection. The thermal seam is unitary. Therefore
$$
\|WAW^{-1}-A\|\le8(e^a-1)=(c-h)/2,\qquad
\|W(A-sP)^{-1}W^{-1}\|\le\frac2{c-h}\quad(|s|\le h).
$$

To control simultaneous superpositions, double $L_2$ in the same order, call this Hermitian operator $D$, and write $S$ for its restriction to the spectral subspace $E$ of $[-h,h]$. This space is the direct sum of the low right and left singular spaces since $D^2$ has respective diagonal blocks $L_2^\dagger L_2$ and $L_2L_2^\dagger$. For a pair in $E$, its fine lifts use $\sqrt3 L_1^{-1}Q_1^\dagger$ on the right component and $\sqrt3 (L_1^\dagger)^{-1}Q_1^\dagger$ on the left. Let $X$ map the pair to its fine lifts and its retained intermediate coordinates. Let $T$ restrict the pair to the deleted bad intermediate sites. Both first Schur rows vanish in the full doubled joint equations. Restricting the output gives
$$
AX-PXS=F,\qquad \|F\|\le\sqrt3\,\|T\|.
$$
Indeed $Q_2^\dagger Q_2$ preserves individual nine-cells. The sole forcing from the deleted coordinates to the retained coordinates is through $Q_1^\dagger$ into fine sites of the same bad cell. With the weight based on $\mathcal B$, $WF=F$. Since $P$ commutes with the weight and $\|S\|\le h$,
$$
\bigl(c-8(e^a-1)-h\bigr)\|WX\|\le\sqrt3\,\|T\|.
$$
Here the norms are operator norms on the entire subspace. On cells at distance at least $r$, the weight is at least $e^{ar}$, and $\|T\|\le1$. This proves the estimate including zero modes.

There is also a bound relative to each vector's own mass on the bad intermediate sites. The [uniform Schur norm](joint_pfaffian_boxes.md) gives $\|D\|\le M_2=4+3/(1/54-1/2592)$. For $v\in E$ split $v=v_G+v_B$ into good and bad coordinates. The good-coordinate compression of $\operatorname{Re}L_2$ is at least $cI$, giving
$$
c\|v_G\|\le\|Dv_G\|\le h\|v\|+M_2\|v_B\|,\qquad
\|v\|\le\frac{c+M_2}{c-h}\|v_B\| .
$$
Multiplying the first estimate of this note by the last bound yields a uniform tail bound for every superposition relative to $\|v_B\|$. For a single doubled eigenvector with eigenvalue $s$, the pencil estimate gives the sharper prefactor $2\sqrt3/(c-h)$ relative to $\|v_B\|$ directly. The estimates allow a mode to occupy several separated bad regions and allow arbitrarily small singular values within the window.

[Independent AI scope review and corresponding Hermitian-subspace estimate](rare_localization_review.md)
