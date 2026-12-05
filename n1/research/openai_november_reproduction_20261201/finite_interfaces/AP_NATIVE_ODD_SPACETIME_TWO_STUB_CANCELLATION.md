# Native canonical one-cross cancellation from spatial conjugacy and centered time reflection

Keep the canonical real onsite cubic \(i p_1p_2p_3\), \(p_c=a_{0,c}+a^\dagger_{0,c}\), its original free source half-density, and the full ordinary AP covariance of AP_NATIVE_ODD_CANONICAL_TWO_STUB_OBSTRUCTION. We give a different exact cancellation locus from the common \(Q_8\) locus. It allows pairwise noncommuting **adjoint spatial loop holonomies**, compared via the original temporal links; it is not a pointwise global color centralizer. It also gives separate control in two directions off that locus.

## Exact two symmetry constraints at a centered source

Use the physical Nambu convention \(C_s(a,b)=a^TJ (I+M_s)^{-1}b\), retaining the actual \(I+\) AP seam and both endpoint half factors. Suppose there is a real orthogonal involution \(B_x\) implementing a site-centered spatial reflection on the Nambu one-body space such that
\[
 B_x^T J B_x=J,\qquad B_xp_c=p_c,\qquad
 M_s(U^{\rm sp})=\overline{B_x M_s(U) B_x^{-1}}.
\]
Here \(U^{\rm sp}\) is the physically reflected adjoint history; free source half factors transform by the same relation. Spatial invariance at this mark makes \(C_s(p_a,p_b)\) real. Thus this condition can be checked on the physical slice matrices and need not be inferred just from a covariant loop.

Independently, suppose the whole slice product is palindromic around the actual center of marked slot \(s\), including the original half factors. Each slice \(S_t\) is Hermitian positive on the one-body space; since opposite slots are paired in reverse order, the centered monodromy is Hermitian positive. More generally on the time-reversed history \(U^{\rm tm}\), \(M_s(U^{\rm tm})=M_s(U)^\dagger\); the equal half factors are required for this precise identity. Because each original real blade \(p_c\) is real and \(Jp_c=p_c\), its covariance equals \(p_a^\dagger (I+M_s)^{-1}p_b\). Consequently the covariance on the reversed history is \(C_s(U^{\rm tm};p_a,p_b)=\overline{C_s(U;p_b,p_a)}\). The unchanged CAR contact gives \(C_s(p_a,p_b)+C_s(p_b,p_a)=2\delta_{ab}\). At an off-diagonal pair, centered time invariance therefore makes the covariance purely imaginary, not necessarily zero.

When both symmetries hold at a mark all projected off-diagonal pairs there vanish exactly. The *complete* cubic one-cross term then vanishes if they hold at just **one** of the two marks, because it is the genuine transported \(a^TXb\) and the corresponding within-mark vector is zero. No opposite-mark substitution, additional Wick ordering, change of spatial source support, or change of thermal normalization is involved. Neither symmetry by itself has this consequence (see the actual controls below).

## Genuine noncommuting holonomies with both symmetries

In the native \(12\times3\times1\times1\) torus at \(m=0\), with only direction 1 gauges active and unit temporal links, let \(R\) send spatial site \(z\) to \(-z\bmod 3\). At an active slot pick actual fundamental links \((u,h,u^{-1})\), where \(h\) is a pure unit quaternion. The middle link reverses to \(h^{-1}=-h\), hence its **adjoint** is unchanged; the other two reverse exactly. Thus \(RTR^{-1}=T^T\) for the actual covariant one-direction shift. In the exact selected-spin transfer of AP_NATIVE_ODD_CANONICAL_TWO_STUB_OBSTRUCTION this leaves the real \(b=2-(T+T^T)/2\) fixed and negates \(P=i(T-T^T)/2\). With \(B_x={\rm diag}(R,R)\) this gives \(B_x S B_x^{-1}=\bar S\); it also holds for the free positive half-density. The second spin decouples exactly in this geometry and cancels in every normalized covariance. The whole argument concerns gauge fields with the full original Wilson scalar at fixed history; a central sign in a spatially reflected fundamental link is not an assertion about invariance of that scalar or the exterior measure.

Take the two link tapes
\[
 H_A=(1,i,1),\qquad H_B=(u,h,u^{-1}),\quad
 u=(0,-2/3,1/3,2/3),\quad h=(0,-2/3,2/3,1/3).
\]
The two direction-one spatial loop holonomies based at site zero are \(i\) and \(uhu^{-1}\). Comparing them at different clocks via actual temporal links (identity here), their adjoint matrices do not commute. The exact companion checks their commutator is nonzero, not just the commutator of basis-dependent adjacent open links. The two repeated non-Abelian palindromic clusters use \(H_A,H_B,H_A\) at slots 2–4 and 8–10; all others are free. At original onsite canonical marks \(s=0,t=6\) the whole time tape is palindromic about each source center, and the spatial reflection fixes site zero. Both actual projected vectors vanish. The separate period-four native tape \((F,H_A,H_B,H_A)^{\times3}\), with \(F\) the free slot, also gives exact zero at both canonical marks \(0,4\) with the prescribed \(N/3\) separation. This example is genuinely noncommuting in the adjoint representation, although highly symmetric; it is not a full gauge ensemble claim.

The companion uses the earlier native modular transfer, exact free half-density and ordinary AP seam, with \(i\mapsto45\) and \(\sqrt{26/5}\mapsto900\bmod 1013\). The vanishing in characteristic zero is the symmetry proof above; the specialization independently verifies all relevant transpose and contact identities and the noncommutation. On the same actual convention the exact space-only control gives \((621,137,588)\) modulo 1013, and the time-only control \((882,239,514)\) modulo 1013. Both controls retain internally palindromic clusters and the original centered canonical source. The relevant inverses exist at that prime, certifying characteristic-zero nonzero. Total replay: 26,609 exact comparisons.

## Quantitative separate debts for the two symmetries

For arbitrary original histories in the previously proved packed-cluster regime, whenever the same spatial-conjugacy relation applies between \(U\) and \(U^{\rm sp}\), it gives \(C_s(U^{\rm sp};p_a,p_b)=\overline{C_s(U;p_a,p_b)}\). At distinct colors the time-reversal relation above gives \(C_s(U^{\rm tm};p_a,p_b)=-\overline{C_s(U;p_a,p_b)}\). These are identities between histories, even without symmetry of \(U\). Assume both actual comparator histories use admissible and commonly supported cluster slots (or a common admissible packed union), share unchanged free source halves, and the two reflection-related transformations stay in the same field and mass convention. Define \(\varepsilon_{\rm sp}\) and \(\varepsilon_{\rm tm,s}\) as the maximum per-link adjoint norm distances to the reflected histories, respectively. Exact two-history resolvent differencing as in AP_NATIVE_ODD_QUATERNIONIC_TWO_STUB gives a same-mark covariance difference \(C\varepsilon h_s^{-5}\): the difference of native transfers contributes the factor \(\varepsilon\) in bounded-rank blocks, and each original marked attachment to that interface has Hilbert norm at most \(C h_s^{-5/2}\). Thus the **imaginary** part is bounded by \(C\varepsilon_{\rm sp}h_s^{-5}\), and the **real** part by \(C\varepsilon_{\rm tm,s}h_s^{-5}\). When the requisite reflected comparisons exist at both marks, the full one-cross relative error in the original normalized odd observable is at most
\[
 C\,\frac{N^6}{(h_s h_t)^5}
 \min\{1,\varepsilon_{\rm sp,s}+\varepsilon_{\rm tm,s}\}
 \min\{1,\varepsilon_{\rm sp,t}+\varepsilon_{\rm tm,t}\}.
\]
The unmodified three-cross sector continues to incur the prior \(C(h_s^{-2}+h_t^{-2})\) error. In particular an exact double symmetry at one source removes the one-cross buffer restriction entirely on histories with those conditions and the original native large-\(N\) flat comparator estimates. The anisotropic modular fixture checks the exact finite cancellation, not those large-\(N\) source-scale assumptions. No physical average, continuum odd norm, or score change follows.
