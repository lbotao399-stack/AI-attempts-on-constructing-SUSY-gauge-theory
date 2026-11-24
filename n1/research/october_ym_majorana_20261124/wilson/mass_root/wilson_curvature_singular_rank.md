# Curvature cost of the small Wilson–Majorana singular subspace

Human operator Li Botao. OpenAI Codex, Wilson-route researcher. Use the [original compact thermal Wilson matrix and source multiplicities](physical_low_rank.md), with mass \(m=-\delta\), \(0\le\delta\le1/2\), on the periodic cubic \(N^4\) lattice. This result applies to its unpinned physical singular list. For every nonnegative \(u\), the number \(N_u\) of right singular pairs at most \(u\), counted once per Majorana pair, satisfies
$$
 N_u\le C\left[1+
  \sum_{p\;\mathrm{fine\ plaquettes}}\|I-\operatorname{Ad}U_p\|^2
         +N^4(u^2-\delta^2)_+^2\right].                            \tag{1}
$$
The same count holds on the left. In particular a uniformly bounded total fundamental Wilson plaquette defect gives uniformly bounded rank at physical thresholds \(u=k/N\), fixed \(k\), at every allowed bare mass. A more local estimate below excludes all negative-mass crossings away from a width proportional to the maximum adjoint plaquette defect on smooth configurations.

**A local Wilson square.** Denote the original forward covariant shifts, including the thermal sign, by \(T_i\) for a lattice axis \(i\). In this proof write \(\nabla_i=T_i-I\), \(H_i=I-(T_i+T_i^*)/2=\nabla_i^*\nabla_i/2\) and \(S_i=(T_i-T_i^*)/2\). Thus the Wilson real part is \(H_0=\sum_i H_i\) and the anti-Hermitian part is \(K=\sum_i\gamma_i S_i\) in the original spin convention. The exact square and the single-axis identity are
$$
 D_W^*D_W=(H_0-\delta)^2-K^2+[H_0,K],
 \qquad -S_i^2=2H_i-H_i^2 .
$$
On expanding the square, the diagonal kinetic term is \(2(1-\delta)H_0+\delta^2 I\). The remaining spin terms are \(-\sum_{i<j}\gamma_i\gamma_j[S_i,S_j]+\sum_{i,j}\gamma_j[H_i,S_j]\). The scalar term for each unordered pair is
$$
 H_iH_j+H_jH_i=\nabla_j^*H_i\nabla_j
    +\tfrac12\big([H_i,\nabla_j^*]\nabla_j+\nabla_j^*[\nabla_j,H_i]\big).
$$
The first term on the right is positive. Every remaining term is a fixed linear combination of a commutator of two signed shifts in distinct axes, preceded or followed by at most one further signed shift; spin matrices are unitary. Commuting two such steps replaces one path by the other around the corresponding elementary face. The difference is exactly a direction transport times \(I-\operatorname{Ad}U_p\), with harmless unitary conjugations and a possible sign. Thus each matrix entry between its two path endpoints has operator norm at most that chord. The spin seam commutes and cancels around the face. The inequality \(2|v||w|\le |v|^2+|w|^2\) charges its form to both endpoint sites.

For concreteness put \(V(x)=1000\sum_{p:\,d(x,p)\le3}\|I-\operatorname{Ad}U_p\|\), with graph distance to the nearest corner of an unoriented face; count each original face occurrence on the torus. All terms just expanded have both endpoints in that neighborhood. To verify the prefactor, for one unordered axis pair the coefficient absolute sums in the commutator expansion, written as commutators of individual shifts, are at most one for \([S_i,S_j]\), two in total for \([H_i,S_j],[H_j,S_i]\), and two for the scalar commutator remainder, including the identity from \(\nabla_j\). Each shift pattern has exactly one translate per initial endpoint and one per final endpoint. There are six pairs, so already 30 bounds the multiplier even with all these patterns at fixed endpoints. The larger displayed constant permits all face repetitions on short tori. Hence as quadratic forms on the full spin-color site space,
$$
 D_W^*D_W\ \ge\ 2(1-\delta)H_0+\delta^2 I-V .                       \tag{2}
$$
Changing \(K\) to \(-K\) changes only the sign of one commutator, giving the same estimate for \(D_WD_W^*\). The coefficient and finite neighborhood in \(V\) are independent of the field and volume, so \(\sum_x V(x)^2\le C\sum_p\|I-\operatorname{Ad}U_p\|^2\) by Cauchy–Schwarz and bounded overlap. For fundamental eigenvalues \(e^{\pm i\alpha}\), the adjoint squared chord is \(4\sin^2\alpha\le 8(1-\cos\alpha)\). Thus the standard fundamental Wilson action defect supplies the stated upper bound. The pointwise gap for uniformly admissible fields is also closely related to the known Wilson-kernel gap estimate of [Hernández, Jansen and Lüscher](https://arxiv.org/abs/hep-lat/9808010).

**Rank and mass threshold.** On the right singular subspace at most \(u\), every vector satisfies \(\|D_W v\|\le u\|v\|\). Therefore
$$
 \langle v,H_0v\rangle\ge(\delta-u)_+\|v\|^2 ,
$$
by the real part of \(D_W\) and positivity of \(H_0\). Insert this lower estimate into half the kinetic term of (2). The resulting form is nonpositive on the entire singular subspace:
$$
 (1-\delta)H_0+\tau-V,\qquad
 \tau=\delta^2-u^2+(1-\delta)(\delta-u)_+ .                        \tag{3}
$$
For \(u\le\delta\), \(\tau=(\delta-u)(1+u)\). Put \(T=(1-\delta)(H_0+N^{-2})\), which is strictly positive. By min–max, twice \(N_u\) is bounded by the dimension of the nonpositive spectral subspace of \(T-[V-\tau+(1-\delta)N^{-2}]_+\).

Here is the finite-volume input to the operator-valued Cwikel–Lieb–Rozenblum bound. The diagonal spin-color operator norm of \(e^{-tT}\) is at most \(C t^{-2}\) at all \(t>0\). Indeed the [periodic heat majorant](physical_low_rank.md) is bounded by
$$
 e^{-(1-\delta)t/N^2}
 \min\left(1,\left[N^{-1}+\sqrt{\pi/(8(1-\delta)t)}\right]^4\right).
$$
Since \(1/2\le1-\delta\le1\), this is bounded by \(Ct^{-2}\) also when \(t>N^2\). The spectral projector of \(T\) onto \((0,E]\) therefore has diagonal blocks of norm at most \(CE^2\), by comparison with \(e\exp(-T/E)\). Stieltjes integration yields diagonal blocks of norm at most \(2CE\) for \(T^{-1}\mathbf1_{(0,E]}(T)\): apply integration by parts to every unit fiber vector. This is precisely the dimension-four hypothesis (3.4) of [Frank, Theorem 3.2](https://doi.org/10.4171/JST/59). Its fiber trace of the square of the scalar potential costs only the fixed dimension 12. To count the nonpositive spectral subspace, add \(\varepsilon I\) to the potential at each fixed finite volume, apply the negative-eigenvalue bound, and take \(\varepsilon\downarrow0\). This proves the local bound
$$
 2N_u\le C\sum_{x\;\mathrm{fine\ sites}}
       [V(x)-\tau+(1-\delta)N^{-2}]_+^2.                            \tag{4}
$$
Use \((-\tau)_+\le (u^2-\delta^2)_+\) and \(N^4(N^{-2})^2=1\) to obtain (1). In particular when \(u\le\delta\) and \(\delta-u\ge 2N^{-2}\), only sites where \(V(x)\ge(\delta-u)/2\) need contribute to (4).

Using all of the kinetic lower estimate in (2) for \(u\le\delta\) gives, if the low subspace is nonzero,
$$
  \|V\|_\infty\ \ge\ \delta^2-u^2+2(1-\delta)(\delta-u)
       =(\delta-u)(2-\delta+u).                                     \tag{5}
$$
Thus if \(\|V\|_\infty<1\), the least singular value is at least \(\max(0,\delta-1+\sqrt{1-\|V\|_\infty})\). This also applies to compact smooth physical fields with arbitrary compatible holonomy and charge. A fixed smooth physical connection sampled on a fixed physical torus has \(\|V\|_\infty\le C_A N^{-2}\) from its plaquette chords. Its real negative-mass zeros on this Wilson branch satisfy \(\delta\le 1-\sqrt{1-C_A N^{-2}}\) for large \(N\); at \(\delta=b/\log N\) the entire singular spectrum stays above \(b/\log N-C_A N^{-2}\). These deterministic estimates do not give a signed partition ratio or a distribution of rough fields.

**Boundary of the rank criterion.** For \(u\le\delta\), (1) is volume-independent on uniformly bounded-action sequences, including singular localized curvature. The constant-field magnetic examples with the corrector at a prescribed negative mass carry a total squared chord of order \(N^4\delta^2\) and a comparable number of low states on their commensurate flux subsequences; see [the magnetic rank calculation](magnetic_low_rank_sharpness.md). On the unrestricted Wilson ensemble the total raw plaquette defect is extensive. Uniform low rank on the finite-action class does not establish uniform infrared source integrability on the critical physical measure.

**Oriented sign on smooth integer-charge transcripts.** There is a further consequence after supplying the continuum lattice-index theorem. Sample one fixed smooth fundamental \(SU(2)\) connection of integer charge \(q\) on the physical four-torus on a nested refinement, e.g. \(N=N_0 3^j\). For all sufficiently fine samples and every
$$
 1-\sqrt{1-\|V\|_\infty}<\delta\le1 ,
$$
the original thermal Wilson–Majorana Pfaffian at mass \(-\delta\) is strictly positive, in the repository's orientation. This includes \(\delta=b/\log N\) for each fixed \(b>0\).

Indeed (2) holds algebraically also at \(\delta=1\), where its kinetic term vanishes. Thus \(D_W(-1)\) has least singular value at least \(\sqrt{1-\|V\|_\infty}\); the triangle inequality for the mass displacement gives the positive singular gap throughout the displayed interval. At mass \(-1\), continuously changing the fermion's temporal seam from \(+1\) to \(-1\) via scalar phases preserves Hermiticity of \(\gamma_5D_W\) (use the inverse phase on the reverse step). All plaquette commutators and their bounds are unaffected. The gap just proved therefore keeps its negative eigenvalue count unchanged, including along the intermediate complex seam where a real Majorana Pfaffian is not required.

Apply [Adams, continuum limit theorem for the Wilson spectral-flow charge](https://arxiv.org/abs/hep-lat/0009026) with mass parameter one and Wilson parameter one to the periodic-spin endpoint. The complexified adjoint link transport lies in \(SO(3)\subset SU(3)\); its bundle connection in the defining three-dimensional representation is the smooth \(SU(3)\) input of that theorem. Its continuum charge is \(4q\), since \(\operatorname{tr}_{\bf3}(\mathrm{ad}\,X\,\mathrm{ad}\,Y)=4\operatorname{tr}_{\bf2}(XY)\). Consequently the integer half-signature of the Hermitian Wilson matrix is \(4q\) up to the chirality convention, exactly for sufficiently fine lattices. This equality transfers to the thermal seam and then to the whole indicated mass interval by the gap. At positive bare mass the half-signature vanishes by accretivity and continuation to large mass. In the real thermal adjoint theory each Kramers doublet crossing changes the physical Pfaffian sign once, as established in [the oriented negative-flux calculation](negative_flux_pfaffian.md). The net change of negative eigenvalue count is therefore \(\pm4q\) individual eigenvalues, or \(\pm2q\) doublets. The original positive-mass orientation gives sign \((-1)^{2q}=1\). This smooth-transcript sign includes topologically nontrivial sectors and follows without assigning a sign to arbitrary finite-action histories.

**Original terminal pin and physical rows.** For the actual repeated Wilson pin \(pQ_{(j)}^*Q_{(j)}\) the prescribed coisometry has norm one and \(p=2/(3^j-1)\). Hence by the singular-value variational principle the pinned count at \(u\) is at most the unpinned count at \(u+p\), with no condition on the preceding gauge histories. At fixed physical terminal resolution \(3^j\) is proportional to \(N\). For \(u=k/N\), (1) then bounds the pinned count by \(C_k[1+\sum_p\|I-\operatorname{Ad}U_p\|^2]\) independently of all those histories, also when the unpinned mass vanishes. On the smooth negative-mass samples above the pin changes the least singular value by at most \(p\). In particular at \(\delta=b/\log N\) it leaves a gap \(\delta-C_A N^{-2}-p>0\) for the entire interpolation from zero pin to its final strength. With the original charge-conjugation orientation the pinned Pfaffian is consequently also strictly positive for every history.

More explicitly one may enlarge a representative smooth transcript to all configurations that, in some fine gauge frame and up to arbitrary link center flips, differ from its fine adjoint links by at most \(r\) in uniform chord. The operator norm cost for \(D_W\) is at most \(8r\) by its eight oriented Wilson projector hops. Choosing the short geodesics in \(SO(3)\) interpolates the adjoint links with the same chord bound throughout, and every interpolation lifts to fine link variables; adjoint Wilson gauge covariance preserves the physical thermal Pfaffian orientation. On this tube the unpinned, respectively pinned, inverse norm is at most the reciprocal of \(\delta-C_A N^{-2}-8r\), respectively \(\delta-C_A N^{-2}-8r-p\), whenever the denominator is positive. Both Pfaffians retain the positive smooth-transcript sign. For original rows \(f_i\), \(i=1,\ldots,2k\), the normalized absolute complementary-minor contraction on that tube is bounded by \((\delta-C_A N^{-2}-8r-p)^{-k}\prod_i\|f_i\|\) in the pinned case, and by its zero-pin value in the unpinned case. Indeed the degree-\(2k\) comass of a skew Gaussian contraction is the product of its \(k\) largest paired singular amplitudes, bounded by its operator norm to the \(k\)-th power. This pointwise inequality integrates against every nonnegative fine gauge/history kernel restricted to the tube, with the *same unnormalized* positive vacuum contribution on the right. At fixed terminal resolution this sign and source bound applies with \(r=c\delta\), any fixed \(c<1/8\), for large \(N\). It supplies an actual local source estimate near each smooth transcript; summing the remaining signed coarse histories is a separate step.
