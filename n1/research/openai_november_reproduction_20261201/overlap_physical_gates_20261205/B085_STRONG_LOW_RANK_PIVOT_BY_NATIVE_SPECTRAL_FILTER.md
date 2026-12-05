# Strong, low-rank canonical pivot comparison from the actual overlap singular block

This refines [the cell-local spectral correction](B085_SPECTRAL_DEFICIT_RANK_AND_BUFFERED_GROWING_ACTION.md) and the [whole-bad-cell strong pivot](B085_GROWING_PIVOT_GAP_AND_ADAPTIVE_RANK4_REENTRY.md), retaining the true original gauge law, canonical \(b\)-tree and AP. The comparison simultaneously has a \(c/b\) inverse gap, correction rank \(O(b^4{\cal E})\), and superalgebraic localization at fine scale \(b\). As a result the actual signed/weak-even coarse density packet theorem holds for any fixed \(\alpha,\gamma>0\) with \(8\alpha+10\gamma<1\), \(b=3^j\lesssim\beta^\alpha\) and \(R\asymp\beta^\gamma\). Unlike the cell-local variant, no \(\gamma>\alpha\) condition is needed. For example this allows \(b\) of order \(\beta^{1/10}\) with \(R\) of order \(\beta^{1/100}\). Neither construction supplies a literal physical \(b\asymp N\) Ward limit.

## A positive, low-rank, compatible spectral addition

Define the **actual** positive operator \(B=D^\dagger D+b^{-2}P_b\) before any modification, with \(P_b=Q_b^\dagger Q_b\). The native local donor bound gives \(14B\ge\bigoplus_c(L_c^{\rm Neu}-W_{\rm loc}|_c+14b^{-2}P_c)\). The good-cell Poincaré argument applies with this coefficient, so for small enough fixed \(\delta>0\) its good cells lie above \(28\delta b^{-2}\). The Neumann heat cutoff of the companion theorem bounds the remaining rank by \(Cb^4{\cal E}\). Hence
\[
 \operatorname{rank}\mathbf1_{B\le2\delta/b^2}\le C b^4{\cal E}.
\]
Choose real even smooth \(h\), \(0\le h\le1\), equal one when \(|x|^2\le\delta\) and zero for \(|x|^2\ge2\delta\). Define
\[
 F=b^{-1}h(b\sqrt B),\qquad M_*=D+\tau P_b+F .
\]
This is solely an auxiliary matrix for inverse comparison, not the fine action or the density's determinant. It is \(\Gamma\)-compatible because both \(D^\dagger D\) and \(P_b\) commute with \(\Gamma\), and it is positive. Its rank respects the bound above.

The exact strong inverse bound follows without a boundary-layer estimate. Put \(E_0=\mathbf1_{B\le\delta/b^2}\). On \(E_0\), \(\|D E_0u\|\le\sqrt\delta\,b^{-1}\|E_0u\|\); on the complement the \(B\) form gives the opposite Poincaré inequality for \(D\) and \(P_b\). By decomposing \(u\), and using \(\|P_bE_0u\|\le\|E_0u\|\), one gets
\[
 \|u\|\le C\big[b\|Du\|+\|P_bu\|+\|E_0u\|\big].
\]
This only uses the exact spectral projection as a proof, not as a changed source. For \(g=M_*u\), the original accretivity and \(h=1\) on \(E_0\) show
\[
 \|P_bu\|+\|h(b\sqrt B)u\|+\|E_0u\|
 \le C\sqrt{b\|g\|\|u\|}.
\]
Also \(b\|Du\|\le b\|g\|+b\tau\|P_bu\|+\|h u\|\), so solving the quadratic inequality gives \(\|M_*^{-1}\|\le Cb\). Its adjoint has the same inverse norm. The actual compressed \(A_*=c_b^{-1}(I-\tau Q_bM_*^{-1}Q_b^\dagger)\) remains bounded by accretivity, as does the original on nonzero-body histories; their difference has rank at most \(\operatorname{rank}F\).

## Superalgebraic comparison locality, with fixed width in coarse units

Use the Hermitian dilation \(\mathscr H\) of the tall operator \(C_bv=(Dv,b^{-1}P_bv)\). Its square restricts to \(B\) on the domain block; since \(h\) is even, the domain compression of \(h(b\mathscr H)\) is exactly \(h(b\sqrt B)\). For a real Lipschitz site distance \(X\), repeated on all dilation components, \(\|\mathscr H^{aX}-\mathscr H\|\le Ca\) for \(a b\le c\): the overlap kernel has the uniform donor exponential bound, and the cell support of \(P_b/b\) pays only \(O(ab)/b\). Never assume the sharp spectral projection itself is local.

Fourier-expand \(F\) in \(e^{i u b\mathscr H}\), compress and divide by \(b\). In this representation truncate the \(u\)-integral at \(L\). The remaining tail is \(O_k(b^{-1}L^{-k})\) for any fixed \(k\), from the smooth cutoff; no dependence on the matrix spectral gap in this estimate. For \(a\le c/(bL)\) the truncated term changes under the weighted conjugation by \(O(a)\): the Duhamel norm inside the integral is \(C ab |u|\exp(Cab|u|)\), and the prefactor \(1/b\) and integrability of \(|u\widehat h(u)|\) give the claim. Hence the truncated comparison inverse is \(O(b)\) in the same weighted norm, by the established unweighted strong bound and sufficiently small tail. Returning from the truncated inverse costs \(O_k(b L^{-k})\) by the resolvent identity.

For two true fine fields agreeing on the enlarged buffer, the change of the dilation acting on its interior is exponentially small by the native sign polynomial for \(D\) and finite cell range of \(P_b\). Duhamel for \(e^{iu b\mathscr H}\), with weight \(a=c/b\), permits propagation error bounded by a polynomial in \(b,|u|\) times \(\exp(-cR+C|u|)\) at fine distance \(bR\). Restrict the Fourier times to \(L=\sqrt R\) (or a small multiple), leaving the uniform superalgebraic tail. Combine this local comparison for the truncated \(F\) with the weighted pivot inverse at \(a=c/(bL)\). This proves for an actual central source column a localized A-comparison error
\[
 \mathrm{poly}(b,R)e^{-c\sqrt R}+C_k\,\mathrm{poly}(b)\,R^{-k}
\]
for arbitrary fixed \(k\), with guarded supports. The same argument at each pair distance yields off-diagonal Schur summability for both \(A_*\) and \(A_*^\dagger A_*\) over the separated packet boxes. This is not an entry count times \(V\); choose \(k\) large enough to sum the four-dimensional shells and dominate polynomial powers of \(b\) for the stated polynomial scale choices.

## Extension of the good actual box and final rank/probability estimates

Use the exact expanded coarse lexicographic tree as the fine lexicographic frame throughout each enlarged comparison cube, as in the local-deficit companion. The frames coincide precisely at the block roots, and all actual fine links are within \(\delta_U=CbR\epsilon'\) of identity if all interior fine faces are below \(\epsilon'=\kappa/(b^2R^2)\). Keep the genuine \(Q_b\) hierarchical paths in this frame. To extend the interior field, write each nearby link \(U_\ell=e^{X_\ell}\), \(\|X_\ell\|\le C\delta_U\), and smoothly taper \(X_\ell\) to zero over a fine buffer of width \(bR\) inside the enlarged good region. The new field is real SU(2), retaining the original AP signs and exactly the interior links. Each extended plaquette chord is bounded by
\[
 C[\epsilon'+\delta_U/(bR)+\delta_U^2]\ll c_1/b^2.
\]
Indeed expand a finite four-link product to its link-log sum with \(O(\delta_U^2)\) error; replacing the four taper values by one common value costs \(O(\delta_U/(bR))\), and the unchanged sum on the true plaquette was \(O(\epsilon'+\delta_U^2)\). Thus *every* cell of the extension has the good gap of the first section and \(F=0\) on the extension. Unlike a sharp truncation of the near-identity links, this works also when \(R<b\).

For the extended matrix and flat matrix the unmodified pivots have inverse norm \(O(b)\): the extension has \(F=0\) yet was proved by the strong comparison above, and the same holds for flat. \(D\) changes by \(O(\delta_U)\) by the native fixed-gap Wilson sign calculus, and the literal hierarchical block row by \(O(b\delta_U)\); with the true factor \(\tau=O(1/b)\), the difference in their coarse actions is \(\le Cb\delta_U\le C\kappa/R\). The guarded buffer compares the original diagnostic to the extension via the superalgebraic estimates. Thus the actual conditional diagnostic columns, good-box signed free sine lower and even/column upper, have exactly the required error after choosing \(\kappa,\eta\) small. A good box is any joint history satisfying the fine-face threshold, not an altered Haar condition. The sum of conditional bad-box probabilities is bounded by \(C\epsilon'^{-2}\mathbb E_B[\mathcal E\mid U_c]\). With \(V/(bR)^4\) candidate cubes, discarding boxes of conditional failure probability \(>\eta/R^2\) costs a fraction \(\lesssim b^8R^{10}/\beta\).

Finally the true vs diagnostic action difference remains uniformly bounded and of rank \(\le Cb^4{\cal E}\). Its conditional positive second-moment trace is therefore \(O(V b^4/\beta)\); trimming the compressed directions above a small \(R^{-2}\) threshold costs at most the fraction \(Cb^8R^6/\beta\). Cauchy transfers the signed line, the exact original full-density variance identity transfers the even bound, and the original matched body pressure and bare marginal dominance are unchanged. The two losses vanish under \(8\alpha+10\gamma<1\); buffered superalgebraic errors can be made smaller than \(R^{-2}\) by fixing an appropriately large power. The resulting packet count and bounds refer to the original conditional body action, not a mass-added model or the diagnostic itself.

Thus an actual C01-style comparison gap and low rank need not be traded against each other in this mesoscopic regime. The actual local soft source, full RG reentry and arbitrary physical-depth Ward matching still remain open. No score change.
