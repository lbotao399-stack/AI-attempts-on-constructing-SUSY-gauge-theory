# Finite-degree two-slice gauge marks at signed Wilson mass

In the original compact thermal Wilson–Majorana state, take homogeneous bare mass in a compact interval \(I\subset(-1,\infty)\) and \(\beta\ge1\). A prescribed finite-degree gauge-invariant polynomial of links on two adjacent spatial slices and their connecting temporal links has a volume-uniform normalized mark on the same signed physical Hilbert space. The degree, number of links, and coefficient norms are fixed. If it vanishes when the two slices agree in temporal gauge, its marked operator has thermal \(L^p\) norm \(O_{I,p}(\beta^{-1/p})\) for every fixed \(p\ge2\). This gives \(O(g)\) for one such normalized mark and \(O(g^2)\) for a separated pair of such marks. The result also covers finite local coherent polynomials attached to that gap in their aligned endpoint halves, with the same volume bounds.

## Exact grouped gap mark

Place the temporal seam outside the chosen gap. In temporal gauge let the original polynomial be \(P(U,V)=\sum_\gamma f_\gamma(U)g_\gamma(V)\), with each scalar factor a fixed finite polynomial of link entries and inverses. Temporal transports are still present in the original gauge-invariant observable. Fixing temporal gauge on the gap sets these transports to identity there while retaining the physical gauge projection at the seam. The exact marked ordinary kernel is \(K_P(U,V)=P(U,V)K(U,V)\). Put
\[
 H_P=K^{-1/2}K_P K^{-1/2}
     =\sum_\gamma (K^{-1/2}M_{f_\gamma}K^{1/2})
                   (K^{1/2}M_{g_\gamma}K^{-1/2}),
 \tag{1}
\]
on finite Peter–Weyl supports in the selected links. Here \(M_f\) is multiplication and \(K\) is the original positive scalar gauge convolution. Unselected link factors cancel in (1). This equation is understood through its band blocks, avoiding a choice of domain for an inverse on spectator links. The full \(H_P\) preserves the physical gauge subspace, since the original grouped polynomial and \(K\) are invariant under simultaneous gauge transformations at the two endpoints. Individual factors in its decomposition may be colored. There is no trace over charged sectors.

In the transfer representation \(T'=K^{1/2}D K^{1/2}\), \(D=vF\), the exact insertion of \(K_P\) in one gap is the midpoint insertion \(H_P\) between (T') factors. To make the identities with unbounded marks precise, project the finitely many selected link labels to at most \(M\) on both sides of \(H_P\). These projections commute with \(K\). The resulting kernel is the same projection of \(K_P\) on both sides. It converges in trace norm to \(K_P\) because \(K_P\) is a finite sum \(M_f K M_g\) with bounded multipliers and trace-class \(K\). For every finite lattice the exact ordered trace with finitely many such grouped marks is the limit of these cutoffs. It is the original integral of the ordered gauge polynomial, or the original Pfaffian minor when a coherent source is present.

A pure creation polynomial at the initial endpoint has local raw Fock density \(FC_+\) and a pure annihilation polynomial at the final endpoint has density \(C_-F\). The bare canonical \(C_\pm\) commute with each scalar gauge kernel factor, so these marks move to the midpoint with \(H_P\), retaining the original ordered product \(C_+C_-\). All local canonical factors have fixed norm controlled by their finite coefficient rows. Gauge invariance is required of the complete marked gap including these factors, and is sufficient for it to act on the physical space. This argument applies to these aligned coherent halves and does not transfer a general misaligned colored factor through a Fock density.

## Finite shift bounds in the irrep basis

A link matrix coefficient of degree \(d\) is a combination of spins at most \(d/2\). Multiplication therefore changes the irrep dimension of that link by at most \(d\), by the Clebsch–Gordan rule. The inverse of a fundamental link is linear in its entries on \(SU(2)\) and has the same bound. Let \(Q_{\boldsymbol\nu}\) denote the joint irrep projection on the selected edge set \(\mathcal L\). Write \(x_e=\nu_e/\beta\). The eigenvalues of the Wilson convolution obey
\[
 1\le \frac{a_\nu(\beta)}{a_{\nu+1}(\beta)}
  =\frac{2(\nu+1)}\beta+
      \frac{a_{\nu+2}(\beta)}{a_{\nu+1}(\beta)}
  \le 1+\frac{2(\nu+1)}\beta .
\]
This uses the Bessel recurrence and monotonicity in \(\nu\), which follows from the Riccati upper bound in the electric spectrum calculation. It holds for every \(\nu\ge1\). On a fixed finite shift the ratio and its reciprocal are therefore bounded by a fixed polynomial in \(1+x_e\), with variation from one bounded by \(C_d x_e(1+x_e)^d\). Adjacent labels have comparable \(x_e\), since \(\nu_e\ge1\). The same applies at every bounded multiple of the shift range.

Consequently a block in (1) is bounded by \(C_P W(\boldsymbol\nu)\), with finite shift range and \(W=\prod_{e\in\mathcal L}(1+x_e)^d\) for some fixed \(d\). If \(P(U,U)=0\), replace its decomposition by \(\sum_\gamma f_\gamma(U)(g_\gamma(V)-g_\gamma(U))\). In this case one factor in each term of (1) is \(K^{-1/2}[K,M_g]K^{-1/2}\). On a shifted block it has factor \((a_{\boldsymbol\nu'}/a_{\boldsymbol\nu})^{1/2}-(a_{\boldsymbol\nu}/a_{\boldsymbol\nu'})^{1/2}\). The ratio estimates and a telescoping product give the stronger weight
\[
 W(\boldsymbol\nu)=\left(\sum_{e\in\mathcal L}x_e\right)
                        \prod_{e\in\mathcal L}(1+x_e)^d.
\]
The same block bound applies to adjoints and to bounded aligned Fock factors. These constants depend only on the stated finite polynomial and coherent coefficients.

## From block bounds to signed thermal norms

For an integer \(n\ge1\), the blocks of \((H_P^\dagger H_P)^n\) are finite sums of paths of length \(2n\) in the finitely many irrep shifts. Along such a path the scalar weight \(W(\boldsymbol\nu)\) varies by at most a fixed factor depending on \(n,P\), so the blocks are bounded by \(C_{n,P}W(\boldsymbol\nu)^{2n}\). Dividing both ends by \(W^n\) gives a uniformly bounded banded operator by the block Schur bound. This proves \((H_P^\dagger H_P)^n\preceq C_{n,P} W^{2n}\) as a quadratic form at each finite irrep cutoff. The same argument applies to \((H_PH_P^\dagger)^n\). It uses the finite band at every multiplication, not an operator-monotonicity claim for taking powers.

Write \(\rho=(T')^{N_t}/Z_m\). The [uniform signed irrep bound][capping] gives \(\mathbb E_m x_e^p\le C_{I,p}/\beta\) for each fixed \(p\ge2\). A monomial \(\prod_e x_e^{p_e}\) of total degree \(p\ge2\) is at most \(\sum_e(p_e/p)x_e^p\) by weighted arithmetic–geometric mean. Thus \(\operatorname{Tr}\rho W^{2n}\) is uniformly bounded in the general case, and is \(O_{I,n,P}(1/\beta)\) in the diagonal-vanishing case, because the latter polynomial has no monomials below degree \(2n\). This gives the claimed two-sided thermal power estimates for the bounded cutoffs. Real powers \(p\ge2\) follow by bounding intermediate powers by the sum of the two enclosing even powers. For a single mark use thermal Cauchy–Schwarz. For multiple marks with a fixed positive fractional separation, apply the [positive Schatten endpoint estimate][words] to these power bounds, with cutoff constants uniform, then pass to the original trace coefficients using the trace-norm convergence of the marked kernels. Two marks need only their quadratic moments and the exact midpoint Cauchy–Schwarz, so their positive gaps need not be macroscopic fractions.

This controls fixed-degree temporal joint gauge coefficients on a bounded number of links at the original signed mass, including diagonal-vanishing polynomial differences. Arbitrary bounded two-slice functions, unbounded-length temporal dressings, and the full conditioned source norm are outside these estimates.

[capping]: signed_closed_flux_capping.md
[words]: signed_uncut_electric_source_words.md
