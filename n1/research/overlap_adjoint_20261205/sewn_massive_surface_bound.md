# A surface bound for the physical positive-mass Pfaffians under sewing

Issue #305, C14 and the November spin-structure comparison. Input main 0dc1e61d49774492b7f992d01f386402136871b4. Li Botao, operator. OpenAI Codex, calculation. Let $p_m$ be the physical fine Majorana vacuum at $0<m\le1$. On two arbitrary admitted thermal fields $U,V$, perform the [reflection and exchange of halves](two_copy_source_sewing.md). If both output fields $W_1,W_2$ are admitted, then
$$
 \left|\log\frac{p_m(W_1)p_m(W_2)}{p_m(U)p_m(V)}\right|
 \le C N^3[1+\log(1/m)]^2 .                                         \tag{1}
$$
The bound also applies to the original three-mass compensated density $G_3(m)$ for $0<m\le1/\sqrt3$. At $m=1/N$ the cost per site is at most $C(1+\log N)^2/N$. Both input and output gauge fields may have a massless kernel. Under a change of any subset of the spin boundary signs on a *single* original gauge field the same estimates hold, and survive integration against any common nonnegative gauge weight. These statements give a full fine-vacuum comparison to the November boundary signs at positive physical mass. The [first lifted scalar](first_lift_spin_structure.md) has its own stronger massive and massless estimate.

### The Wilson stencil at the cuts

Reflect the second input first. The reflection preserves its singular values by the [Wilson and overlap reflection identities](sources20_temporal_forms.md). Conjugate the direct sum of the resulting two Hermitian Wilson matrices by the sitewise unitary that swaps copies in the second half. Spin chirality commutes with this swap. In either time half away from its boundary, the conjugated shifts are precisely those of the two sewn outputs. A difference is possible only for bonds connecting different halves, including the temporal seam. Its range is supported on the union of their endpoint slices, so the difference of these Hermitian Wilson matrices has rank at most $R=C_0N^3$. Changing finitely many spin signs on one lattice gives the same rank bound by the union of the corresponding hyperplanes. All sixteen spin structures in the sign comparison have the same Wilson gap from plaquette admissibility; scalar seam signs cancel around every elementary face.

### Singular-value decay for the difference of the half overlaps

Write $H,H'$ for the two Hermitian Wilson matrices being compared in the common coordinate space. Both have spectrum with $1/2\le H^2,(H')^2\le49$ in the sense of the separate form inequalities. In the normalized half overlap truncate the inverse-square-root series at order $n$, as in the [finite-range construction](finite_range_compensated_endpoint.md). The two sign approximants are polynomials of degree $2n+1$ and each half-overlap remainder has norm at most $49(97/98)^{n+1}$. For a degree-$k$ polynomial, the range of the difference of its values is contained in
$$
 \sum_{j=0}^{k-1}(H')^j\operatorname{ran}(H'-H)
$$
by telescoping each power; here the sum means the linear span of these subspaces. Left multiplication by chirality does not change rank. Thus the difference of the true massless Dirac matrices, denoted by $\Delta D$, has an approximation of rank at most $(2n+1)R$ with norm error at most $98(97/98)^{n+1}$. Singular min–max and $\|\Delta D\|\le2$ give for all $j\ge1$, in decreasing order,
$$
 s_j(\Delta D)\le C\exp[-c(j-1)/R].
$$
No locality of a massless inverse enters this estimate.

The physical matrix $D_m=m+(1-m)D$ has $\|D_m^{-1}\|\le m^{-1}$. The determinant ratio of the two massive matrices equals $\det[1+(1-m)\Delta D\,D_m^{-1}]$. The inequality $|\det(1+A)|\le\prod_j(1+s_j(A))$ follows by exterior expansion and the trace norms of the exterior powers. Taking half the log for the oriented positive Majorana weight bounds its upper log ratio by
$$
 \tfrac12\sum_{j\ {\rm singular\ coordinates}}
 \log\left(1+(C/m)e^{-c(j-1)/R}\right)
 \le C' R[1+\log(1/m)]^2 .
$$
Split the sum at $1+\lceil (R/c)\log(1+C/m)\rceil$. Before the split every term is bounded by $\log(1+C/m)$, and afterwards the geometric tail costs $C'R$. Reversing the endpoints gives the absolute value in (1). In $G_3=p_m^3p_{\sqrt3m}/p_{\sqrt2m}^3$ all three masses are at least $m$, so the same bound follows with a fixed factor seven.

For the fixed-rank physical terminal top coefficient at *positive* mass one may replace each $D_m$ in its Pfaffian by $D_m+t_B Q_B^*Q_B$ with $t_B=1/(Bc_B)$, $B=N/32\ge3$, $c_B=(1-1/B)/2$. Its inverse still has norm at most $1/m$ by accretivity. Comparing two endpoints adds a difference of projections of rank at most twice the sum of the fixed terminal ranks and bounded norm. Sorting singular values after this addition shifts the above sequence by at most that fixed rank, giving an extra $C_r[1+\log(1/m)]$ in (1). The common contact prefactors cancel. Reflection of a top coefficient may change the chosen averaging tree; pulling the original pin through the unitary or reflection comparison preserves its rank and norm, which is all this bound uses. Equivalently, by the determinant lemma each top coefficient divided by its own positive vacuum lies between $c_B^{r/2}$ and $c_B^{r/2}(1+t_B/m)^{r/2}$, since the compressed inverse is accretive. This latter argument avoids requiring reflection covariance of the tree.

### Spin structures above the physical mass scale

For a change of spin signs the vacuum also satisfies the upper bound
$$
 \left|\log\frac{p_{m,\chi}}{p_{m,\chi'}}\right|
 \le C V\int_m^1 e^{-c uN}\frac{du}{u}
 \le C V\,\frac{e^{-c mN}}{c mN}.
 \tag{2}
$$
Here $\chi,\chi'$ are sign characters on the same doubled torus, with the original unitary link field lifted periodically. For a graph-distance function $f$ of Lipschitz constant one, the weighted Wilson sign contour gives
$\|e^{\alpha f}D e^{-\alpha f}-D\|\le C\alpha$ uniformly for small $\alpha$, as in the [first-lift deck calculation](first_lift_spin_structure.md). Take $\alpha=c u$ at mass $0<u\le1$. The conjugation error of $D_u$ is at most $u/2$, giving weighted inverse norm at most $2/u$. The weighted norm of $1-D$ is bounded. The kernel of $(1-D)D_u^{-1}$ between sites separated by distance $d$ therefore has norm at most $(C/u)e^{-c u d}$. The derivative of the log Pfaffian is half the sector trace of this operator. In the difference of the two character-projected traces the identity deck translation cancels, and each of the fifteen other translations joins sites at distance at least $N$. The factor $1/16$ in the character projection cancels the cover-volume factor sixteen. This gives the integrand in (2) times $CV$. All sector Pfaffians agree at $u=1$, proving (2).

For the original positive-mass terminal density add at most $(r/2)\log(1+t_B/m)$ to the bound (2), by the last determinant lemma. In particular, for $mN/\log N\to\infty$ both spin-structure ratios tend to one uniformly before gauge integration, since $Bt_B=1/c_B$ stays bounded. The same conclusion holds at the three levels of the compensated product if $\sqrt3m\le1$. At fixed physical mass $Nm$ the surface estimate (1) is the stronger large-volume bound here.

The comparison for sewn fields concerns the fermion factors. Each gauge face outside the cuts is permuted, whereas a newly formed face can have arbitrarily small collar weight at an interface. A cutoff-independent bound for the remaining integrated massless vacuum fraction or for the original physical terminal ratio is open.
