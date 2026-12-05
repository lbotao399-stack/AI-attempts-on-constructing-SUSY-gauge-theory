# Prescribing all terminal gauge links at vanishing action and physical spectral cost

Issue #305, adjoint overlap C14/C15/C18. Li Botao, operator. OpenAI Codex, derivation. Base `58fbd7b0611039cd06e0ace8ca38b06991ee76a2`. Take the actual fine holonomies $U$ of a fixed smooth connection on $N=32b$, $b=3^j$, with the physical thermal seam. Let $d$ be a positive integer tending to infinity with $d/b\to0$. For **every** assignment $W$ of fundamental links on the terminal lattice there is a real admitted fine field $U'$ with those exact products and
$$
 |E(U')-E(U)|\le C(d^{-1}+N^{-2}),\qquad
 \|Q_b(U')-Q_b(U)\|\le C\sqrt{d/b},
$$
where $E=S_W/4$ and $Q_b$ is the original hierarchical averaging matrix. For each ordered singular value of the fine overlap,
$$
 |\sigma_i(D')-\sigma_i(D)|
       \le C d^{-3/4}(\sigma_i(D)+N^{-1}).
$$
Constants are uniform in the target $W$. If the seed is flat identity and $d=\lceil\sqrt b\rceil$, the original positive massless vacuum density $p$ and the complete physical top density $T_b$ satisfy
$$
 \sup_W\left(\left|\log\frac{p(U')}{p(1)}\right|
       +\left|\log\frac{T_b(U')}{T_b(1)}\right|\right)\le C b^{-1/4}.
                                                                    \tag{1}
$$
The gauge weight also has log ratio to its value at identity bounded by $C(1+\beta)/\sqrt b$. These are pointwise witnesses in every fiber, in the original unscaled normalizations.

### Changing the fundamental products

On the last $d$ positive fine edges of each straight terminal line use right multiplications $U_i e^{X_i}$. Choose one traceless anti-Hermitian logarithm of norm at most $\pi$ of the original line product inverse times the target link. On each of the $d$ edges conjugate this logarithm divided by $d$ by the original suffix product from just after that edge to the endpoint. Moving all insertions to the right of the full original product then gives $d$ identical exponential factors. They yield the exact prescribed fundamental link including its center sign. All positive lines have disjoint edges. The changed links have total norm displacement at most a constant and fourth-power sum at most $C d^{-3}$. Affected plaquettes number at most $C d$ and each changes in chord by at most $C/d$; the seed chords are $O(N^{-2})$ by smoothness. This gives the asserted action difference, and the straight homotopy $U_i e^{sX_i}$, $0\le s\le1$, remains in the strictly positive collar at all sufficiently fine cutoffs. Since the central collar is smooth and invariant under inversion, its gradient vanishes at identity and the log collar cost has the same bound by Taylor's theorem. In particular there is no index change on this deformation.

A composing path within a terminal cell is coordinatewise monotone from its root. To use any modified edge it must reach the last $d$ layers in its longitudinal coordinate. The final intercell edge cannot occur on such a path. At most $4(d+1)/b$ of the sites of each terminal cell can therefore change their average transports. The norm of each difference of real transports is at most two. The disjoint rows with weights $b^{-2}$ and Cauchy–Schwarz give the claimed operator estimate.

### A relative estimate for the physical Wilson sign

Write $\nabla_U$ for the four unscaled covariant forward differences. For any spin-colour lattice vector $v$, using unweighted lattice sequence norms,
$$
 \|v\|_4\le C(\|\nabla_Uv\|_2+N^{-1}\|v\|_2)
       \le C_U(\|Dv\|_2+N^{-1}\|v\|_2).                              \tag{2}
$$
For the first inequality use the site norm of the vector, whose scalar nearest-neighbor differences are bounded by the covariant ones, also across the spin seam. Multilinearly interpolate those nonnegative scalar values on unit microscopic cubes of the side-$N$ torus. Finite-dimensional norm equivalence on the reference cube bounds the discrete fourth norm by that of the interpolant. Its derivative norm is controlled by the discrete differences and its second norm by the discrete second norm. Rescaling the usual four-dimensional torus Sobolev inequality proves the first bound. The [Wilson polar form estimate](plaquette_low_mode_count.md) gives $\|\nabla_U v\|_2^2/2\le14\|Dv\|_2^2+30e\|v\|_2^2$ with seed adjoint face cap $e\le C_U/N^2$. This proves the second bound.

For the seed's Hermitian Wilson matrix $H$ write $R(t)=(H-it)^{-1}$ for real $t$. The uniform Wilson gap gives $\|R(t)\|\le C/(1+|t|)$. Commuting each covariant shift with $H$ costs at most $C_U/N^2$ in norm: all its noncommuting factors are two different directional shifts or their inverses, with plaquette commutators. The identity for commuting a shift through an inverse and the first inequality of (2) give
$$
 \|R(t)v\|_4\le \frac{C_U}{1+|t|}\,(\|Dv\|_2+N^{-1}\|v\|_2).
                                                                    \tag{3}
$$
Now replace $X_i$ by $zX_i$ on all chosen links, using analytic inverses on reversed hops for complex $z$. For $|z|\le\sqrt d$ the norm of the perturbed Wilson matrix minus $H$ is at most $C|z|/d$, so its resolvent on the imaginary axis has the same uniform bound by Neumann inversion. Its stencil difference acting on $w$ has second norm at most $C|z|d^{-3/4}\|w\|_4$ by Hölder on the finitely many directions. The local coefficient displacements have fourth norm at most $C|z|d^{-3/4}$ and first norm at most $C|z|$. By analytic continuation of the real resolvent difference formula for the Wilson signs, the overlap difference is an integral of the perturbed resolvent, the stencil difference and $R(t)$, times the unitary chirality and the fixed half-sign prefactor. The absolute integral of $(1+|t|)^{-2}$ is finite. Therefore
$$
 \|(D(z)-D)v\|_2\le C_U |z|d^{-3/4}(\|Dv\|_2+N^{-1}\|v\|_2).        \tag{4}
$$
At $z=1$ apply (4) in the singular min–max both from above and from below to obtain the asserted ordered spectral estimate. Together with the unchanged index and the smooth seed's next gap this preserves the minimal pure chiral kernel and its physical gap on each of the [smooth detected seeds](full_chiral_saturation.md).

### Unscaled physical weights

Let $P=Q_b^*\Pi Q_b$, where $\Pi$ is the complete terminal identity or a terminal chiral projection in the [original Pfaffian source formula](chiral_terminal_zero_modes.md). On an invertible seed one may also take $P=0$. Write $t=(bc_b)^{-1}$ with $c_b=(1-b^{-1})/2$. Assume the seed has gap at least $c/N$ off its kernel, and $\Pi Q_b$ on that kernel has least singular value at least $c>0$ whenever there is a kernel. Then $L=D+tP$ satisfies $\|L^{-1}\|\le C N$. Indeed on the orthogonal complement of the kernel, $D_c^{-1}$ is accretive and has norm at most $C N$. With $Q_c,Q_0$ the restrictions of $\Pi Q_b$ to that complement and kernel, the matrix $A=1+t Q_c D_c^{-1}Q_c^*$ has $\operatorname{Re} A\ge1$, $\|A\|\le C$. The inverse of the complementary block of $L$ is $D_c^{-1}-t D_c^{-1}Q_c^*A^{-1}Q_cD_c^{-1}$ of norm at most $C N$. Its kernel-space Schur complement is $tQ_0^*A^{-1}Q_0$, with Hermitian part at least $t c^2/\|A\|^2$. Both off-diagonal blocks are $O(t)$. The block inverse formula yields the stated bound, also when the kernel is absent. Consequently $\|D L^{-1}\|\le1+t\|L^{-1}\|\le C$.

Freeze $P$ at the seed temporarily. Equation (4) gives $\|(D(z)-D)L^{-1}\|\le C |z|d^{-3/4}$. Also
$$
 \|(D(z)-D)L^{-1}\|_1\le C |z|,\qquad |z|\le\sqrt d,                \tag{5}
$$
where the norm on the left is the trace norm. In fact (3) bounds the norm from the full second-norm input to each individual spin-colour row of $R(t)L^{-1}$ by $C/(1+|t|)$, since the sequence fourth norm bounds its supremum norm. Each changed Wilson hop uses at most twelve such input rows. Its trace norm after this composition is bounded by $C/(1+|t|)$ times its coefficient displacement. Sum these displacements, bounded in first norm by $C|z|$, and integrate with the bounded perturbed resolvent. This proves (5) without a factor of microscopic volume.

For large $d$ the operator-norm bound is below $1/2$ on the whole disk. Thus $\tfrac12\operatorname{Tr}\log[1+(D(z)-D)L^{-1}]$ has a single analytic power series there and modulus at most $C|z|$ by (5). Its real part is the log ratio of the two absolute Pfaffians at the real endpoint; orientations there are positive for the physical sources. Restoring the actual real projection $P'$ changes the result by at most $C_r\sqrt{d/b}$: its norm difference is $O(\sqrt{d/b})$, rank at most $2r$, and $t\|(D'+tP)^{-1}\|\le C$ by the preceding estimates. The resulting Pfaffian is strictly positive. This proves uniform boundedness of the unscaled log ratio to the same smooth seed, including for a lifted detected kernel. For a unit vector in the new kernel, (4) gives $\|Dv\|\le C d^{-3/4}/N$, so the smooth complementary gap bounds its distance to the old kernel by $C d^{-3/4}$. The averaging estimate then preserves the original detection margin. For a purely chiral seed and source the known powers of $t$ and $1+t$ in its Pfaffian agree at both endpoints. Hence the detected reduced coefficient itself has a bounded log ratio.

At identity take $P=0$ or the full physical projection. The derivative of the frozen-projection analytic log at $z=0$ vanishes. It is a linear functional of the Lie-algebra directions on all the changed links. A constant $SU(2)$ gauge change conjugates every direction simultaneously, while leaving both the seed and the frozen projection invariant. Averaging the directions over constant gauge changes gives zero in each copy of the adjoint algebra. The bound $C\sqrt d$ on the radius-$\sqrt d$ circle and Cauchy's inequalities now bound the sum of all terms of order two and higher at $z=1$ by $C/\sqrt d$. Restoring $P'$ as before gives (1). The finer vacuum has free thermal gap $c/N$, so $T_b(1)/p(1)$ lies between $c_b^{r/2}$ and $c_b^{r/2}(1+C Nt)^{r/2}$ at the fixed rank. Thus every terminal fundamental field even has witnesses with bounded original unscaled terminal ratio at mass zero and vanishing log gauge cost on the logarithmic coupling family. The Haar mass of such witnesses in the original fiber integral still needs a cutoff-independent estimate.
