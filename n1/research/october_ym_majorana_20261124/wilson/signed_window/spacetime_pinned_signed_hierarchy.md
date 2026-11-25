# A four-dimensional signed Wilson bound for the prescribed terminal hierarchy

Take the original thermal Wilson theory on the cubic fine torus of volume $V=N^4$, at $\beta=4\log N/K$, with $K>0$. At every positive side-three blocking depth $j$ let $V_j$ be the number of terminal sites, $b=3^j$, $p=2/(b-1)$ for a pinned terminal spinor, and $p=0$ for an integrated terminal spinor. Fix all terminal gauge links arbitrarily. The normalized transitions, forest coisometries and scalar pin contact are the [original ones](physical_terminal_window.md). Put

$$
 A=\frac{773}{10240},\qquad a=A^{-1/5},\qquad D=6\beta+8 .
$$

For every fixed $0\le b_0<5a/1728$, every $-b_0/\beta\le m\le0$, and $V_j=o(\beta)$, there are $h\ge c_{b_0}/\beta$ and $\delta\le\exp(-c_{b_0,K}\beta^2)$ for all sufficiently large $N$ such that the actual conditional signed partition $Z_m(V_{\rm term})$ is positive. For $F_{j,k}$ the full original, unnormalized $2k$-row comass at the indicated pin, including all singular fibers and saturation,

$$
 1\le\frac{Z_{\rm abs}(V_{\rm term})}{Z_m(V_{\rm term})}
 \le\frac{1+\delta}{1-\delta},\qquad
 \frac{\int F_{j,k}\,d\mu_{V_{\rm term}}}{Z_m(V_{\rm term})}
 \le h^{-k}\frac{1+\delta}{1-\delta} .                                  \tag{1}
$$

The measure contains the complete positive gauge history weight and common pin normalization. Arbitrary bounded complex joint gauge spectators cost their supremum norm. For fixed $V_j\le V_*$ and any fixed $p_*>0$, the theorem extends to the shrinking margin

$$
       -\frac{5a}{288D}+C_{K,V_*,p_*} D^{-7/6}\le m\le0,\qquad
 h\ge c D^{-7/6},\qquad \delta\le N^{-p_*}.                             \tag{2}
$$

**Five simultaneous squared chords.** In the [six forward spacetime plaquettes](sign.md) let $s_x$ be the least singular value of the six stacked adjoint rotations minus identity at an interior vertex. If $s_x\le s$, choose a real unit minimizing direction, with chord displacements $\delta_i$ under the six rotations. Their squared sum is at most $s^2$. Choose a maximal-amplitude rotation with axis $n_1$. The [projective-axis triangle inequality](joint_spatial_plaquette_caps.md) gives $|(R_i-I)n_1|\le\delta_1+\delta_i$ on each of the other five faces. For $s>0$ set $x_i=|(R_i-I)n_1|^2/s^2$ for those faces. For any nonempty subset $S$, the matrix taking $(\delta_1,(\delta_i)_{i\in S})$ to $(\delta_1+\delta_i)_{i\in S}$ has squared operator norm $1+|S|$. Therefore $\sum_{i\in S}x_i\le1+|S|$. Taking $S=\{i:x_i>1\}$ yields $\sum_i(x_i-1)_+\le1$. Its region in the positive orthant has volume

$$
 \sum_{k=0}^{5}\binom5k\frac1{k!}=\frac{773}{60} .
$$

Indeed choose the coordinates above one; their excesses range over the unit $k$-simplex and each other coordinate ranges over the unit interval. Conditional on the exterior, force the scalar $d$ on the target spacetime box, while all other boxes retain their bad-box scalars. The target scalar is fixed on the entire original one-link fiber and its forced Pfaffian is positive everywhere. Each of the other five plaquettes has a private link and each squared chord relative to $n_1$ has conditional density at most $D/4$ by the [positive Wilson-link density theorem](planar_wilson_link_density.md). Fix the first plaquette's private edge, drop maximality, and apply the five conditional estimates successively. The union over the six choices gives

$$
 \mathbb P(D s_x^2\le t\mid\text{exterior})\le At^5,\qquad
 A=6(773/60)/4^5 .
$$

The value at zero follows by continuity from above. For $Y_x=\min(a,D s_x^2)$ this implies conditional mean at least $\int_0^a(1-At^5)dt=5a/6$.

**Four-dimensional Neumann boxes.** Choose positive slack $z$ and put $d=(5a/6-4z)/(48D)$ and $L=\lfloor c z/\sqrt d\rfloor$ for a sufficiently small fixed $c>0$. Each box has four side lengths in $[L,2L]$. A normalized mode of its internal covariant half-Laplacian $W_B$ of energy at most $d$ has site norm $f$ with $\sum_{x\in B}|f_x^2-|B|^{-1}|\le4L\sqrt d$ by scalar Neumann Poincaré. Telescoping the four hops of every tested plaquette counts each bond at most six times, giving $\sum_{x\;\mathrm{interior}}s_x^2 f_x^2\le48d$. Extend $Y$ by zero on the omitted upper boundary of relative size at most $4/L$. Consequently its interior average on a low box is at most $5a/6-2z$ for $L^{-1}=o(z)$ and small enough $c$. The same statement holds with fixed $z$ when $L\to\infty$. One of sixteen coordinate parity classes, each of at least $|B|/32$ interior sites, has mean this low. The tested unit cubes in each class are disjoint. The conditional bounded-variable exponential inequality of the [spatial mean proof](mean_spatial_plaquette_gap.md) gives a forced conditional bad-box probability at most $16\exp(-c_a |B|z^2)$, uniformly over its full exterior. Thermal spin signs cancel around all plaquettes.

**Original signed normalization.** Give every bad spacetime box its scalar bonus $d$, obtaining the unpinned auxiliary precision $D_{\rm aux}$ with Hermitian part $H\ge hI$, $h=m+d>0$. Its Pfaffian is positive by continuation in the common mass. In the reflecting-walk count of the [near-threshold logarithmic estimate](near_threshold_spatial_box_comparison.md), four coordinates give $\#\{\lambda(W_B)\le E\}\le C(1+|B|E^2)$. Here $|B|d^2\le C z^4$, so at most a constant number of levels lie below $2d$. Summing the higher inverse levels in dyadic bins gives $C(d^{-1}+|B|)\le C|B|$ in both regimes below. Deleting all crossing bonds from $H$ gives the direct sum of the four-dimensional Neumann blocks with the corresponding masses. Thus the logarithm of the ratio for forcing one additional good box is bounded by $w_B=C[d|B|+\log(1+d/h)]$, by integrating its compressed inverse trace from zero to $d$. The same $w_B$, after increasing $C$, bounds that box's log determinant correction in the complete exterior-power comparison. In particular, at every fine history,

$$
 F_k\le \operatorname{Pf}_{\rm aux}\,h^{-k}
       \exp\left(\sum_{B\;\mathrm{bad}}w_B\right) .                      \tag{3}
$$

This follows by bounding the product of $1+s_i(X)$ by $\det_{\operatorname{ran}P}(I+dPH^{-1}P)$ for the projection $P$ onto all bad boxes, exactly as in the near-threshold proof. The Neumann direct sum gives its product over those boxes. No positive transfer inequality is needed for a spacetime-dependent mass.

Writing $v=|B|$, suppose $w_B\le c_a v z^2/4$ with $c_a$ diminished to absorb the prefactor sixteen. The forced comparison then gives an auxiliary conditional bad probability $q_B\le\exp(-3c_a v z^2/4)$. Put $T=\sum_B e^{w_B}q_B$. In the auxiliary probability the all-good complement has mass at most $T$. Its integral with the product correction in (3) is at most $T e^T$: union over one marked bad box, expand the remaining factors $1+(e^{w_C}-1)1_{C\;\mathrm{bad}}$, and apply the conditional bounds to their intersections. Thus the unpinned good vacuum is at least $(1-T)Z_{\rm aux}$ and the exceptional unpinned $2k$-row integral is at most $h^{-k}T e^T Z_{\rm aux}$.

On the all-good set the fine precision has real part at least $hI$. The pin $p Q_{(j)}^\dagger Q_{(j)}$ preserves the lower bound and increases the positive vacuum Pfaffian by the determinant lemma. The pointwise binomial pin expansion in complementary minors costs on the exceptional set at most $(1+p/h)^{6V_j}$, uniformly in the intermediate history. Bound each last normalized gauge kernel by its two endpoints, whose ratio is $e^{2\beta}$, and integrate all earlier normalized transitions. Relative to the true pinned positive good vacuum the exceptional $2k$-row integral is at most $h^{-k}\delta$ with

$$
 \delta=e^{8\beta V_j}(1+p/h)^{6V_j}\,\frac{T e^T}{1-T} .               \tag{4}
$$

Taking $k=0$ supplies its true signed denominator and proves (1) simultaneously at all degrees. For fixed strict $b_0$, choose $z>0$ small and fixed so $d-b_0/\beta\ge c_{b_0}/\beta$. Then $L^4z^2\ge c_{b_0}\beta^2$, $w_B=o(vz^2)$, and (4) yields the claimed superpolynomial rate for $V_j=o(\beta)$. In (2) choose $z=B D^{-1/6}$ with $B$ sufficiently large in terms of $K,V_*,p_*$. Then $L^{-1}/z\to0$, $v\ge c_B D^{4/3}\gg d^{-1}$ and $L^4z^2\ge c B^6 D$. Take the coefficient in (2) large enough that $h\ge z/(48D)$. Thus $w_B=o(vz^2)$ and, since the number of boxes is at most $N^4$, (4) is at most $N^{-p_*}$. The growing real-link kernel loss in (4) is included in the choice of $B$.

**Full physical sources.** For each original row with norm $u_i$ and mark radius $r_i$, and terminal generator radius $H_*$, apply (1) to the original signed polynomial after removing its exact terminal contact. In the [contact norm](physical_contact_norm.md), its normalized nonconstant coefficient sum is at most

$$
 \frac{1+\delta}{1-\delta}(\cosh X-1),\qquad
 X=h^{-1/2}\left[\sum_{i\;\mathrm{source\ rows}}r_i u_i
             +\frac{12 V_j H_*}{\sqrt b\,c_j}\right],\quad c_j=(1-b^{-1})/2.
$$

When this bound is $u<1$ the logarithm costs at most $-\log(1-u)$. For bounded physical row resolutions away from zero, finitely many fixed rows and radii, their weights are $O(N^{-1/2})$ and $b=N/V_j^{1/4}$. Consequently even the full-support cost $e^{a_*V_j}$ for fixed $a_*>0$ preserves convergence to zero in both regimes. The fixed real terminal derivatives of the contact norm obey the same conclusion by its product-rule proof. With the original integrated signed partition in the denominator, the [complex source estimate](complex_physical_sources.md) also applies: use (3) with $p=0$ and $\mathbb E_{\rm aux}\exp(\sum_{B\;\rm bad}w_B)\le e^T$, then $Z_m\ge(1-T-T e^T)Z_{\rm aux}$. The new common ratio is at most $e^T/(1-T-T e^T)$; the last complex kernel and binomial pin factors of that estimate are the same. In particular its positive-degree analytic source norm tends to zero on each fixed physical grid under the same tube condition $16V_*(\cosh t-1)<K$, including (2), with at most additional powers of $\log N$. The interacting Ward mass at fixed physical separation remains undetermined here.

**A local polynomial representative at each prescribed grid.** Use the [polynomial sea and skew covariance](polynomial_bosonic_source_reduction.md) built directly on the original fine links from $D_m^\dagger D_m$. Its proof uses only the pointwise upper bound $W_h=\max_k h^k F_k$ and the integral of its exceptional part. Equation (3) supplies both on this larger four-dimensional interval. In the original repeated block, expand the terminal pin into $6V_j$ pairs with its exact signs and coefficient $p$ and keep all terminal and original linear rows. In each integrand replace the original unpinned comasses' underlying tensors by the ordered Pfaffians of the polynomial covariance times the positive polynomial sea. This defines one explicit comparison for every coefficient of the original integrated hierarchy, including the vacuum. The exact external terminal contact is restored by multiplication afterward.

For details write $M_R=2/h+\sqrt{R/(\Lambda h)}$, $e_R=2q^R/h$, $\alpha_R=3N^4\delta_R$ in the notation of the polynomial construction. Write $W=\sqrt h X$, $S=6V_j$, and for $M>0$ put

$$
       C(M)=(1+pM)^S\cosh(\sqrt M W).
$$

The elementary symmetric expansion over pin pairs and ordered distinct source generators bounds the entire weighted positive series by $C(M)$, coefficient by coefficient in the scalar $M$: the aggregate row weight is $W$ and a $2k$-row compressed Pfaffian has norm at most $M^k$. By [unitary skew congruence](polynomial_bosonic_source_reduction_review.md), changing a covariance by at most $e_R$ changes a $2k$-row Pfaffian by at most $k e_R M^{k-1}$ when both covariance norms are at most $M$. Hence on the all-good set the difference of the two full polynomials, at a fixed history, has weighted coefficient sum at most its **positive unpinned true vacuum** times

$$
       (e^{\alpha_R}-1)C(M_R)+e_R C'(M_R).
$$

This uses the original signed pin expansion also in the polynomial representative, so the transport dependence of $Q_{(j)}$ causes no loss. Upon integration with prescribed real terminal field, the good unpinned measure divided by its actual signed pinned partition is at most $1/(1-\delta)$. On the exceptional set both weighted polynomials are bounded by $(1+e^{\alpha_R})W_h C(M_R)$ in sum. Dividing their exceptional integrals by the same true signed partition costs at most

$$
 (1+e^{\alpha_R})C(M_R)e^{8\beta V_j}
              \frac{T e^T}{(1-T)(1-\delta)} .
$$

These scalar estimates can also be applied separately to each coefficient before taking its gauge supremum, and then summed using the same uniform row weights. They allow norm-one joint spectators. Since $M_R=O(h^{-1}\log N)$, $S p M_R\to0$ and $M_R W^2\to0$ for the physical rows above, $C(M_R)$ and $C'(M_R)$ stay bounded. The strict mass interval gives an error below each fixed $N^{-r}$ for every such real prescribed grid; in (2), increasing its fixed slack coefficient achieves any prescribed finite $r$. The same rates hold if the polynomial representative is divided by its own real scalar vacuum: its vacuum divided by the true vacuum differs from one by at most the established error. The logarithm after contact removal preserves the rates for the displayed physical rows by its convergent near-one series. Each of these estimates also permits the fixed full-support factor $e^{a_*V_j}$.

Alternatively divide the joint density by the original, unconditioned signed partition. For a fixed grid $V_j\le V_*$, removal of the last kernels on any fixed complex tube $|v_e|\le t$ costs at most $K_0^{4V_*}\exp[4\beta V_*(\cosh t-1)]$, polynomial in $N$ at fixed $K,V_*,t$. All other gauge transitions integrate to one after taking row bounds. The same superpolynomial comparison in the strict interval therefore holds on every fixed tube (and with any prescribed inverse power in (2) by increasing its mass slack). This assertion concerns the approximation error. Vanishing of the actual complex positive-degree norm has the smaller tube restriction stated above. Local fine words in separated odd clusters at fixed physical separation have zero comparison Wick coefficient in the **unpinned** law once their separation exceeds $2R+1$; with a true terminal pin its additional pairs can connect clusters and their contributions must be retained as above.
