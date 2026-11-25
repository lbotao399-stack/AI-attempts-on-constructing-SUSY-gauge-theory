# Canonical source radius and rapid convergence at a physical Wilson pin

Fix the running constant $K>0$ and a strict mass margin $0<b<b_{\rm pole}$. Take the compatible cubic refinements and original measure of [the full canonical theorem](critical_mass_canonical_all_running.md), with $\beta=4\log N/K$ and $-b/\beta\le m\le0$. Weight each original Majorana generator by any fixed $h>\sqrt{2G_4(0)}$ in the canonical coefficient sum, leaving all external radii intact. Radius $h=14/25$ suffices. For every $s>0$ the normalized functional obeys
$$
                  1\le\|\langle\cdot\rangle_m\|_h
                     \le 1+C_{s,b,K,h,M}N^{-s}.
$$
This holds at every real seam, both unconditionally and with every terminal link prescribed at fixed even side $M$, with the terminal gluino either integrated or fixed to zero. Each additional history-dependent row $u$ costs $C_b\sqrt\beta\|u\|$. At a fixed physical resolution the canonical estimate and mixed physical row bounds also hold simultaneously along the signed magnetic mass zeros below.

**Single-coordinate constant.** The Green constant is the scalar integral from [the canonical heat bound](critical_mass_canonical_real_edge.md). Writing $\phi(p)=\tfrac14\sum_{\mu\;\mathrm{axes}}\cos p_\mu$ on the Brillouin zone, and using its normalized Lebesgue measure $dp/(2\pi)^4$, translation by $(\pi,\pi,\pi,\pi)$ takes $\phi$ to $-\phi$. Positivity and monotone convergence give
$$
 2G_4(0)=\frac14\int\frac{1}{1-\phi(p)^2}\frac{dp}{(2\pi)^4}
         =\frac14\sum_{k\ge0\;\mathrm{return\ orders}}
                     \int\phi(p)^{2k}\frac{dp}{(2\pi)^4}.
$$
The integral at order $k$ is the number of closed $2k$-step lattice walks from the origin divided by $8^{2k}$. In dimension one this count is $\binom{2k}{k}$. Adding one axis interleaves its $2j$ steps with the old walk in $\binom{2k}{2j}\binom{2j}{j}$ ways, summed over $0\le j\le k$. For $k\ge1$ the two signs of $\phi$ contribute equally. On its nonnegative half $1-\phi(p)\ge |p|^2/(2\pi^2)$ by the scalar sine bound on $[-\pi,\pi]$. Consequently
$$
 \int\phi^{2k}\frac{dp}{(2\pi)^4}
 \le\frac{2}{(2\pi)^4}\int_{\mathbb R^4}
            e^{-k|p|^2/\pi^2}\,dp=\frac{\pi^2}{8k^2}.
$$
The [integer replay](verify_canonical_green_radius.py) bounds the partial Green sum through $k=128$ strictly between $309473/10^6$ and $309474/10^6$. The rest costs at most $\pi^2/(32\cdot128)$. In particular
$$
       2G_4(0)<311915/10^6<5/16<(14/25)^2 .
$$

**Preparing directly in the pinned Gaussian.** Write $P=Q_{(j)}^*Q_{(j)}$ for the actual history-dependent physical block projection of rank $12M^4$. It is real on adjoint color, acts trivially on spin, and commutes with charge conjugation $C$. Use $D_{m,p}=D_m+pP$ with $p=2/(3^j-1)$ for the true pin or $p=0$ for the integrated gluino. At fixed $M$, $p=O_M(N^{-1})$. In the [transformed cofactor calculation](critical_mass_canonical_pole_edge.md) use the same box mark $A$, and replace $D_m$ by $D_{m,p}$ in $R=I+\lambda D_{m,p}$ and $D'=D_{m,p}R^{-1}$. Put $S=\operatorname{Re}D'+A/2$. The proof still gives $R^* S R\ge c_b Q$, where $Q=W+\beta^{-1}I$. Indeed $\operatorname{Re}D_{m,p}=W+m+pP$, with $pP\ge0$, and for each fixed $0<\epsilon<1$,
$$
 D_{m,p}^*D_{m,p}\ge
 (1-\epsilon)D_m^*D_m-(\epsilon^{-1}-1)p^2I .
$$
Choose $\epsilon$ small compared to the strict intermediate box margin in the original argument. The $O_b(p^2)$ loss is $o(\beta^{-1})$. All remaining bounds of the contact proof apply: $\operatorname{Re}R\ge (1+\lambda m)I$, $\|Q^{-1/2}D_{m,p}^*\|\le C_b+p\sqrt\beta$, and the original contact term is $-\lambda I$ also for the pinned inverse. Its all-fields positive envelope $L_{i,p}$ for tiling $i$ is exactly
$$
 L_{i,p}=\det(I+\lambda A)^{1/2}
             \operatorname{Pf}\big(C[D_m+pP+(I+\lambda A)^{-1}A]\big).
$$
Positivity follows by increasing $m$ to zero and then positive mass, with the mark and the pin fixed. The same gap holds for every pin strength between zero and $p$. The unpinned lifted precision has inverse norm at most $C_b\beta$ on every field. The finite-rank determinant lemma and the positive orientation therefore give
$$
          (1-C_b\beta p)^{6M^4}
             \le L_{i,p}/L_{i,0}\le (1+C_b\beta p)^{6M^4}.
$$

Use the finite list of compact trial columns $v_i$ from the full canonical theorem, writing $f_i$ for a coordinate. On good sites the $Q^{-1/2}$ residual of $f_i-CD_{m,p}v_i$ exceeds its unpinned bound by at most $p\sqrt\beta\|v_i\|$. This tends uniformly to zero on the fixed finite list. The same holds with the auxiliary positive mass $\mu=1/\beta$. In the prepared-pair identity the comparison inverse is now $[C(D_\mu+pP)]^{-1}$, which still factors with norm at most one between the two $Q^{-1/2}$ rows since $\operatorname{Re}(D_\mu+pP)\ge Q$. The mass difference term $(m-\mu)v_i^T C v_j$ is unchanged. Thus the squared prepared Gram cost on a good coordinate is at most $2G_4(0)+O(\eta^2)+o(1)$, and its remaining cofactor cost is at most $C_b\eta+o(1)$, where $\eta$ is the prescribed trial tolerance. Choose $\eta$ sufficiently small for their row costs to sum to less than $h$. A failed site costs a fixed factor, since its trial is zero and the one-site negative Sobolev norm is uniformly bounded. The fine maximum of all original pinned coefficients divided by $h^{\rm degree}$ is bounded by $L_{i,p}e^{Bn}$ for each tiling, where $n$ counts sites whose fixed neighborhood has action exceeding $J$, the local energy budget. Here $B$ is finite, and unprepared extra rows have the stated $C_b\sqrt\beta$ cost.

**Vacuum cancellation before estimating the pin.** On each tiling's spectrally unmarked event the original pinned vacuum equals $L_{i,p}$ exactly. On its complement its modulus is at most $L_{i,p}$. The positive ratio bound above and the [prescribed-field spectral estimate](critical_mass_subpole_prescribed_hierarchy.md) give a relative marked fraction $O(e^{-c_b\beta^2+8\beta M^4})$ in $L_{i,p}$. Hence its integral relative to the true signed pinned vacuum is one plus that error. For the nonnegative excess $L_{i,p}(e^{16B n_i}-1)$, where $n_i$ counts internal failed sites of tiling $i$, use the same ratio bound on the excess alone. Its integral relative to the signed pinned vacuum is at most a fixed multiple of the unpinned unconditioned excess relative to the unpinned signed vacuum times $e^{8\beta M^4}$. This follows by the last positive kernel oscillation applied to numerator and denominator, using the spectrally unmarked positive vacuum for the lower bound at the prescribed links. The unconditional unpinned estimates give
$$
 O_{J,b,K,h}\big(e^{-(J/64-K)\beta}+e^{-c_b\beta^2}\big)
$$
for this excess before the terminal cost. Choose $J/64>K+8M^4+sK/4+1$. The fixed trial radius and all coloring constants may depend on $J$; eventually every site is internal to one of the sixteen translates. Positive Hölder for their geometric mean gives the asserted upper bound. In particular the pin correction $O_M(\beta/N)$ multiplies only rare positive quantities. The unit insertion has value one under the exact pinned normalization.

**At exact signed magnetic zeros.** Fix the physical $K$, a compatible cofinal refinement ending at the chosen even $M$, and a radius $h>\sqrt{2G_4(0)}$. With $B_N(R;m)$ the original two- and zero-gluino magnetic-string measurement, [the signed endpoint theorem](critical_mass_subpole_physical_endpoint.md) supplies for each fixed sufficiently large integer $R$ an exact thermal root of
$$
                      m+B_N(R;m)/\beta=0 .
$$
Every root selected on its stated interval eventually lies in $0<-\beta m\le b_R=b_{\rm pole}-(b_{\rm pole}-B(R))/2<b_{\rm pole}$, with $B(R)\to b_{\rm pole}$. For this fixed $R$ apply the preceding canonical theorem at $b_R$ with exponent $2R$. Increase the cutoff threshold so its error is at most $N^{-R}$ and its mixed row constant $C_{b_R}\sqrt\beta$ is at most $N^{1/R}$. Also impose $N\ge R^2$, convergence of the magnetic measurement within $(b_{\rm pole}-B(R))/4$, and the [separated odd estimate](critical_mass_subpole_separated_sources.md) at most $N^{-R}$ for all degrees through $2R$, unit row norms and separation at least $N/R$ in the original unconditioned thermal sea. Choose increasing thresholds tending to infinity and take the last attained $R=R_N$. Then $R_N\to\infty$, $R_N/N\to0$ and $-\beta m_N\to b_{\rm pole}$. On this sequence the full canonical norm is $1+O_s(N^{-s})$ for every fixed $s>0$ also at every prescribed terminal field and either pin choice. A physical row whose fine norm is bounded by $C N^{-1/2}$ has mixed cost at most $C N^{-1/2+1/R_N}$. Every fixed polynomially normalized separated odd thermal correlation vanishes faster than every inverse power of $N$. Thus these genuine interacting zeros with their complete source estimates fail the physical odd-propagation lower required for the Wilson mass trajectory.
