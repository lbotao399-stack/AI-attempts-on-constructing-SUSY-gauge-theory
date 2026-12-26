# Two-sided prediction from observed ranges at physical heights

Use [the inputs and conclusions (1)–(6)](cone.md) with $P>0$ and write $l=2+N$. This section gives an integrated estimate on the original measure and identifies one **unpaid ordinary vacuum expectation**. It can use the entire left and right output arrays before any bounded endpoint contraction. Neither the new matrix to average nor the law multiplying it contains an inserted inverse. In particular it does not require a high moment of a divided pair.

## 1. A positive matrix of observed ranges

Use complex column vectorization on the output matrices, with dimension $m$. Put $F_c=FE_c$, $Z_c=E_c Z$, $b_c=b_N(x_c)$. Keep $0<c<1$ with $b_c\ne0$. On this list define two commuting positive matrices and their parallel sum
$$
 L_c=I\otimes F_c F_c^\dagger,\quad
 R_c=(Z_c^\dagger Z_c)^T\otimes I,\qquad
 D_c={b_c^2\over q} (L_c:R_c).                                     \tag{7}
$$
In their joint diagonalization use $u:v=uv/(u+v)$ if $u+v>0$ and zero otherwise. This has support the **intersection** of their ranges. All marks use whole spectral projections and the complete physical $B_j$ rows of one history. Dependence on the inverse height in (1) is absent in (7). In particular
$$
 \sum_c\mathrm{Tr} D_c\le C_{j,d} W_N,\quad W_N=a Z_w/q
$$
by domination by $b_c^2 L_c/q$ and (2). On $\mathbb P_0$ let $y_c=b_c\,{\rm vec}(A_c)$. Use $\#$ for the Moore–Penrose inverse. Then
$$
 y_c\in\operatorname{ran} D_c,\qquad
 \sum_c y_c^\dagger D_c^\# y_c
   =q\sum_c(\|F_c^\# A_c\|^2+\| A_c Z_c^\#\|^2)
   \le e.                                                         \tag{8}
$$
In the common support the reciprocal in (7) is the sum of reciprocals before the scalar rescaling. On the left of $A_c=F_c K Z_c$, $F_c^\# F_c$ is an orthogonal projection and on the right so is $Z_c Z_c^\#$. Apply $k_c$ to the remaining leg in each summand. This proves (8) also for dependent rows. In zero directions always impose the support condition.

For comparison the one-ended scalar splitting communicated from the independent draft **95ac68aef7fc3361fdbc969a34d84e63dd4cda76**, §5, follows by writing $X=FK$, $p=\|XE_I\|^2/\|X\|^2$ (zero for $X=0$). Then $XE_I Z=pT+X(E_I-p)Z$, and $\|X(E_I-p)\|^2=\|X\|^2 p(1-p)$. This verification only uses the relayed formula. We do not import a claim from that draft. Formula (7) exploits the simultaneous measured ranges before any choice of sign, without estimating the product of a configuration-dependent inverse energy and an error variance in expectation.

## 2. Account for every local Fourier measurement

Take the direct sum of the supports in (7), with $D=\oplus D_c$ **only in this section** denoting that block matrix. Write $\mathcal H$ for the output matrix space. Define maps to $\mathcal H$ by $U y=\sum y_c$, $W y=\sum w_c y_c$, and $V(t)y=\sum(\cos(t x_c)-1)y_c$. Use normalized Lebesgue integration on $[-\tau_*,\tau_*]$, and set
$$
 J=D^{-1}+U^\dagger U+l^{2P}\int V(t)^\dagger V(t)\,dt,\qquad
 \mathcal R(w)=W J^{-1} W^\dagger.                                 \tag{9}
$$
All inverses here are on the specified supports. The empty list gives zero output. The time Gram is finite, with scalar entries
$$
 1-s(x_c)-s(x_d)+\tfrac12(s(x_c-x_d)+s(x_c+x_d)),\qquad
 s(v)=\operatorname{sinc}(\tau_* v),\quad \operatorname{sinc}(v)=\sin(v)/v
$$
with value one at zero. Compress the indicated identity blocks to the supports. Thus the statistic requires only eigenprojections, the wave rows and finite matrices. It is Borel, using the ordered distinct eigenvalues on each multiplicity set. No derivatives at collisions are used.

For $|w_c|\le1$ define $A(w)=\sum w_c b_c A_c$. On every vacuum draw the *same* nonnegative scalar
$$
 \xi=e+\|Uy\|^2+l^{2P}\int\|V(t)y\|^2dt
$$
obeys
$$
 {\rm vec}(A(w))\,{\rm vec}(A(w))^\dagger\preceq \xi\,\mathcal R(w),
 \qquad \mathbb E_0[Y_0\xi]\le C_{j,d,P,\Delta}\int Y_0\,d\lambda_j . \tag{10}
$$
The first follows from $y^\dagger J y\le\xi$ by Cauchy–Schwarz in the $J$ metric, the second from (3) and (6), subtracting the value at zero. In particular the error of a bounded linear contraction normalized by its predicted root variance is in $L^2$, with zero-output convention on null directions. The matrix $\mathcal R$ is the **least** positive upper bound on $(Wv)(Wv)^\dagger$ over $v^\dagger J v\le1$. In direction $u$ use the normalized $J^{-1}W^\dagger u$ when nonzero. This optimality refers to the ellipsoid, not to all constraints of the microscopic theory.

To see the two-height test explicitly, drop the nonnegative time Gram. By multiplication or completion of squares this increases (9) to
$$
 \mathcal R_0(w)=\sum |w_c|^2D_c-
       \left(\sum w_cD_c\right)(I+\sum D_c)^{-1}
       \left(\sum\bar w_cD_c\right).                                \tag{11}
$$
No commutation at different heights is needed. For a sharp interval $I_0$, put $L=\sum_{I_0}D_c$ and $H=\sum_{I_0^c}D_c$. Then (11) is $L-L(I+L+H)^{-1}L$. It is at most $L$, and has trace at most
$$
 m+\min_{Q=Q^2=Q^\dagger}\mathrm{Tr}\big[(1-Q)L+QH\big]
  =m+\tfrac12(\mathrm{Tr}(L+H)-\|L-H\|_1).                          \tag{12}
$$
Indeed for any matrix $Q$, $(1-Q)L(1-Q)^\dagger+Q(I+H)Q^\dagger$ equals (11) plus a nonnegative square centered at $L(I+L+H)^{-1}$. For projections minimize by the positive spectrum of $L-H$. If the two aggregate ranges are orthogonal this costs only $m$, even when both energies are large. On **any measurable part of the true joint law** satisfying $\mathrm{Tr}(L+H)-\|L-H\|_1\le B$, (10) gives $\mathbb E_0[\|A(1_{I_0})\|^2;\ {\rm part}]\le C(m+B/2)$, simultaneously for adaptive choices obeying that test. This includes destructive interference after a scalar contraction. Smooth overlapping masks are covered by (9)–(11) directly, not by treating them as disjoint.

For example two equal masses on orthogonal rank-one measured directions have the same two trace tags as the same masses on one common direction. For $L=rP_1,H=rP_2$ with unit rank, (11) has trace $r/(1+r)$ in the orthogonal case, $r(1+r)/(1+2r)$ in the coincident case. Trace tags cannot pay the latter by the former. This is a finite range example. The [axial analysis](axial.md) tests the stronger time Gram in the actual ensemble.

## 3. The exact remaining integral

Define
$$
 h_N=W_N^{-1}\max_{|w_c|\le1}\mathrm{Tr}\,\mathcal R(w).
$$
It is nonnegative, bounded by $C_{j,d}$ by (7) and $J\ge D^{-1}$, and uses no mixed matrix $A_c$. The maximum on a finite polydisc is measurable, for instance by a countable dense set. Give it value zero on vacuum zeros. For any measurable event $\mathcal B$ of the entire draw,
$$
 \boxed{\displaystyle
 \mathbb E_0\!\left[{\bf1}_{\mathcal B}\sum_c b_c\|A_c\|\right]
 \le C_{j,d,P,\Delta}\sqrt{W_N\,\mathbb E_0[{\bf1}_{\mathcal B}h_N]} .} \tag{13}
$$
Indeed $\sum\|y_c\|\le\sum_{r=1}^m\sum_c |(y_c)_r|\le m\sup_w\|Wy\|$ by choosing the phases coordinate by coordinate. Use (10), then Cauchy–Schwarz. Every output constant is fixed at this stage. For the first moment of one given smooth or sharp profile one can replace $W_N h_N$ by just $\mathrm{Tr}\,\mathcal R(w)$ on the right. Low physical intervals up to any fixed height eventually lie in the plateau of (6).

Thus on $h_N\le B/W_N$ the entire band has uniformly bounded **squared** variation in the sense of $\mathbb E_0[{\bf1}\,(\sum b_c\|A_c\|)^2]\le C B$. On $h_N\le l^{-\epsilon}/W_N$ its first absolute moment is $O(l^{-\epsilon/2})$. Each event of probability $o(1/W_N)$ is harmless without an energy-biased probability. Conversely if a low window has first absolute moment $M$ on any event, (13) forces the ordinary vacuum integral of $h_N$ there to be at least $M^2/(C^2 W_N)$. In particular a divergent first moment requires failure of the following bound (14).
$$
 \boxed{\qquad
 \mathbb E_0 h_N \ \le\ C_{j,d,\Delta,P}/W_N
         \ \asymp\ C_{j,d,\Delta,P}/((1+N)Z_w).
 \qquad} \qquad\text{Unproved.}                                   \tag{14}
$$
The probability here is exactly $p_0\,d\mu/\mathcal Z$, not an inverse-weighted law. An ordinary probability estimate $O(1/W_N)$ for the failure of $h_N\le B/W_N$ suffices. A bounded first moment does not imply (14). This test still requires **joint** spectral information about both rows. Scalar mass derivatives forget the matrices (7).

## 4. What passing (14) would buy at fixed volume

Suppose (14) holds on the separated output sets at level $j=s+1$ needed for two fixed level-$s$ rows. Take supports with room for their one-step pullback collars so this is a finite collection of separated sets. Alternatively take any fixed $j>s$ permitting that separation. Then on a common refinement of the selected cutoff sequence, the two actual rows on the observed history from $s$ to zero have signed limits **in variation on that history** for all continuous functions of the physical height on $[0,\infty]$ against the plateau-weighted family. In particular the smooth shrinking low window has an iterated limit, the atom at zero, and its complement tends to the full answer minus that atom. No vanishing of this atom follows from (14) alone.

Here are details of the implication. Disintegrate on links and tags at $j$ against the fixed reference law. For $\|w\|_\infty\le1$ let $f_N$ be the vector density of the expectation of $A(w)$ there. Cauchy–Schwarz on each fiber of the finite vacuum gives $\|f_N\|^2$ bounded by the product of the densities of $\xi\,d\mathbb P_0$ and $\mathrm{Tr}\mathcal R(w)\,d\mathbb P_0$. The first is bounded by (10), the integral of the second by (14). This gives a uniform $L^2$ bound. Apply the compact transfer of [density §§2–3](../../overlap_adjoint_20261205/overlap_mixed_density_dec25.md) to this coefficient. The substitution acts on the two external indices by the actual $S_s$ with waves, on the same history. The height mask is fixed before this step. There is no added centered cross because chirality is opposite. The finite likelihoods and matrix kernels converge in Hilbert–Schmidt norm on the selected fixed-level subsequence. Compactness and a countable diagonal give strong $L^2$ convergence at $s$ for a dense set of continuous tests. Multiplying by all subsequent conditional laws preserves $L^1$ convergence as in density §3. This is variation convergence on the fixed history, extended by (13) to every continuous test. It does not imply variation convergence on the height coordinate.

For the atom, pass also to a weak limit of the positive spectral marginals $\mathbb E_0\sum b_c\|A_c\|\delta_{x_c}$ on the compactification. These have bounded mass by (13). In the limit the variation norm of the answer on a continuous test $w$ is bounded by $C\int |w|$ against this positive limit, using the bounded later substitutions. Hence the vector functional extends to its $L^1$ space. Dominated convergence there handles any smooth low mask with fixed plateau shrinking to the origin. The extension at $1_{\{0\}}$ defines the atom. A sufficient test for zero atom is $\lim_{\delta\downarrow0}\limsup_N \mathbb E_0\mathrm{Tr}\mathcal R(w_\delta)=0$ by (10), where $w_\delta(x)=\chi(x/\delta)$, $\chi=1$ near zero with compact support. At each fixed cutoff the strict positive-height contribution tends to zero as $\delta\downarrow0$. This does not justify reversing the order. The total unfiltered sum and the old high tail agree by (6), so the complementary assignment requires no new high assumption.

An additional constraint on any such limit follows by (6) integrated against smooth time tests supported in $(-\tau_*,\tau_*)$. Their cosine transforms vanish at infinity. The finite-height part therefore has cosine transform equal to the full answer on that interval by continuity, including at zero time. In particular the signed mass at infinity is zero. If after any fixed bounded history contraction the finite-height measure also has a positive exponential moment of its total variation, its cosine transform is analytic on a strip. Uniqueness of the Fourier transform of the even extension then forces the whole contracted measure to be the full answer times the atom at zero. This last hypothesis is additional. The short interval by itself is insufficient.

## 5. A smaller test for smooth windows

In fact for iterated smooth limits replace (14) by the following demand (20).
$$
 \sup_{N}\ \sup_{w}\ \mathbb E_0\mathrm{Tr}\,\mathcal R(w)<\infty,     \tag{20}
$$
where $w$ ranges over deterministic smooth compactly supported functions on $[0,\infty)$ constant near zero, with $\sup(|w|+|x w'|)\le1$, and $w_c=w(x_c)$. The expectation now precedes the supremum. There is no all-height variation conclusion here. This version is also **unproved**. It has the same pointwise obstruction (15) after a fixed rescaling of a smooth mask.

To verify sufficiency repeat the fiber argument for the resulting linear functionals on profiles. For each compact transition range enlarge it slightly, and take a countable dense set in the indicated norm, possible by separability of $C^1$ on compact intervals and constancy on both ends. Obtain the strong $L^2$ limit at $s$ separately for each such test by compactness. Use the uniform linear bound to extend to all the profiles on one selection, taking a countable exhaustion. Later history likelihoods are bounded uniformly and converge pointwise in the parameters, so the same strong convergence holds in $L^2$ on the fixed product reference space. Write $X(w)$ for the limit. Its norm is bounded by a constant times the profile norm.

Apply the disjoint-block argument of [bands §3](../../overlap_adjoint_20261205/overlap_window_bands_dec25.md) in this Hilbert space. For a smooth low mask $\chi$ equal to one on $[0,1]$ and zero from 2 on, the annuli $\chi(2^k x)-\chi(2^{k+1}x)$ have bounded overlap and bounded profile cost. Every finite signed sum of them therefore has bounded image. If arbitrarily late disjoint blocks of consecutive annuli had image norms bounded below by $\epsilon>0$, independent signs on $M$ such blocks would give mean squared norm at least $M\epsilon^2$. Thus the low sequence is Cauchy. For arbitrary intermediate widths the differences from the adjacent dyadic masks again have bounded cost with supports on scaled compact annuli. Any subsequence of nonvanishing differences admits a further disjoint sequence, contradicting the same estimate. This also handles a change to another fixed shape. In particular (20) is sufficient for a bottom vector in variation on the fixed history and for the complementary limit, without imposing a zero value on that vector. The argument at this strength need not produce a finite measure in the height coordinate.

## 6. Undivided implementation

Nothing in (10) requires computing $K$ on a kernel. For example on $p_0>0$ one may write the cross between **different** heights in $p_0\|\sum w_c b_c A_c\|^2$ in undivided form. For a first row $f$ and an opposite first row $g$ take the centered slots $fE_c,\bar f J_{\rm spin} E_d,gE_c,\bar g J_{\rm spin} E_d$ in this order, and multiply by the two line signs. Only the pairing $(1,3)(2,4)$ survives. Its permutation sign is minus and the product of line signs is minus. The value is $p_0 A_{c,fg}\overline{A_{d,fg}}$ by the paired reality of the two blocks. At coincident heights both matches must be kept in the complete square. Complex time or profile weights are inserted on the resulting entries with their conjugates. The rank restrictions in this calculation are essential. At any vacuum zero, use the top and the actual complementary ket as in [border §1](../../overlap_adjoint_20261205/overlap_window_border_dec25.md), not this product of divided readings. The passage to (13) uses only a first moment of the positive bound in (10).
