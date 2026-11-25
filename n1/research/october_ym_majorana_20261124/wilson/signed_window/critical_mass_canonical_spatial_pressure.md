# All canonical Wilson sources at the prescribed pole and through arbitrary vanishing mass

Keep the original one-antiperiodic thermal sea, the cubic side $N$, volume $V=N^4$, and $\beta=4\log N/K$ at any fixed $K>0$. Let $m=m_N\to0$ be real, including $m=-b_{\rm pole}/\beta+c/\beta^2$ at any fixed $c$. Give the original Majorana coordinates weight $h>\sqrt{2G_4(0)}$ in the [canonical coefficient sum](critical_mass_canonical_real_edge.md). The external radii are unchanged. Set $u=|m|+\beta^{-1}$. For the actual signed thermal expectation,
$$
 1\le \|\langle\cdot\rangle_m\|_h
 \le \exp[C_h N u(1+N^3u^{3/2})].
 \tag{1}
$$
The bound is simultaneous in every degree, including saturation, against arbitrary bounded joint coefficients of the entire gauge history. Each additional row $f$ costs at most $C_h u^{-1/2}\|f\|_2$, multiplicatively, with any history dependence. On $|m|\le M_1/\beta$ the upper exponent is at most $C_{h,M_1}V/\beta^{5/2}$. In particular $h=14/25$ suffices by the [return-walk estimate](critical_mass_canonical_pinned_radius.md). No mesobox divisibility is required.

**Spatial comparison.** Write $W$ for the covariant half-Laplacian and $W_{\rm sp}$ for its spatial part on each time slice. Choose $0<\epsilon<1$ with $2G_4(0)/(1-\epsilon)<h^2$. In the original [time-local spatial lift](critical_mass_contractive_cofactors.md) use $d=4u/\epsilon$ and the direct sum $P$ of the spatial projections on $W_{\rm sp}\le d$. Eventually $d<1/4$. With $D=D_m+dP$ and $S=W+m+dP/2$,
$$
  2\operatorname{Re}D=dP+2S,\qquad
  S\ge(1-\epsilon)W+uI .
$$
Indeed $W\ge W_{\rm sp}$ and $\epsilon W_{\rm sp}+dP/2\ge\min(\epsilon d,d/2)I\ge2uI$. This comparison uses no commutation of the temporal shifts with $P$. Use the three independent channel blocks $[\sqrt d\,P,S^{1/2},S^{1/2}]$ in the bordered determinant of the spatial lift, taking the first channel on $\operatorname{ran}P$. The contraction there bounds each original undivided Pfaffian coefficient by the positive lifted vacuum times the product of the $S^{-1/2}$ norms of the individual rows. More explicitly, the determinant bound uses both the input and output row lists; charge conjugation and transpose give the same norm for the paired rows since $S$ is real on color and scalar on spin. The square root restores the single row factor in the Pfaffian. The fixed comparison remains valid on original singular fields.

For each canonical unit coordinate $e$, scalar heat domination gives
$$
  \|S^{-1/2}e\|^2
    \le (1-\epsilon)^{-1}[2G_4(0)+o(1)]<h^2 .
$$
In the scalar heat integral the finite-time part converges to its infinite-volume value, and the tail after $T\ge1$ is bounded by $C/T+C/(Vu)$ uniformly. This follows by the periodic Fourier heat bound $C[(1+t)^{-2}+V^{-1}]$ and $u\ge1/\beta$. A noncanonical row instead costs at most $u^{-1/2}\|f\|_2$. Thus the positive lifted vacuum bounds the complete original canonical dual maximum field by field, also in mixed degrees. The [positive transfer ratio](critical_mass_contractive_cofactors.md) compares its partition to the actual signed $Z_m$ by at most $\exp[C N d(1+N^3d^{3/2})]$: the shift is time local, with rank $C(1+N^3d^{3/2})$ per slice. This proves (1).

At a fixed prescribed even terminal side $M$ after $j$ original side-three steps, the same absolute numerator can be bounded relative to the **unconditional** $Z_m$. Add the actual terminal pin $pQ_{(j)}^*Q_{(j)}$, $p=2/(3^j-1)$, to both Dirac matrices, or take $p=0$. Its nonnegative real spin-scalar form increases $S$. The positive comparison vacuum costs at most $(1+p/u)^{6M^4}$ times the unpinned comparison by the determinant lemma and $\|D^{-1}\|\le u^{-1}$. Bounding the last normalized gauge kernel by its upper-to-lower ratio introduces at most $e^{8\beta M^4}$, and all preceding kernels integrate to one. These factors multiply (1) for the undivided conditional coefficients after the usual common blocking constants are removed. An estimate relative to the signed vacuum at that prescribed field and at a propagating mass remains open.
