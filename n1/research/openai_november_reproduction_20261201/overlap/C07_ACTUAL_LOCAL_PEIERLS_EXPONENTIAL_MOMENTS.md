# C07: true flat-hard-fiber Peierls surgery and local exponential energy moments

## Scope and inputs

Use the actual first factor-three hard coarse gauge output, at a flat coarse output (including flat torons with holonomy), the actual compact SU(2) smooth collar, the exact AP adjoint overlap+C01 lift on every originally admitted field, and the positive source-free lifted scalar Pf(C L). Write the actual normalized law as
\[
d\nu_\beta(U)=Z^{-1} e^{-\beta S_W(U)/4}\Big(\prod_p w(U_p)\Big)\operatorname{Pf}(CL[U])\prod_e dH(U_e).
\]
Here \(U_e\) ranges over the exact independent free Haar coordinates after based increasing-coordinate forest fixing and elimination of the solved edge in each retained factor-three line. Reconstruct solved fine edges exactly as originally prescribed. Retained Grassmann source terms remain the exact C04 coefficients; none is integrated or changed in the definition of the positive law. Thus no replacement of unlifted physical Pf, vacuum division of a coarse source, or removal of overlap/Pf zeros in retained variables occurs. The gap constants are uniform for a fixed bounded real \(m\)-range as in C01–C04.

Let \(U^0\) be the true flat lift of the fixed coarse output (as in the earlier annealed Hard Fiber paper); set \(u_e=\log(U_e(U_e^0)^{-1})\), \(r_e=|u_e|\). Based forest path fills in the existing exact hard-fiber calculation imply **pointwise bounded-range coercivity**: for a constant \(C_0\), each independent \(e\) has a fixed list \(A_e\) of at most a fixed number of original fine faces within a bounded radius such that
\[
 r_e^2\le C_0\sum_{p\in A_e} E_p,\qquad E_p=2(2-\mathrm{Tr}\,U_p),\quad S_W=\sum_p E_p.
\tag{1}
\]
The at-most-18-plaquette fill (6 for internal edges) together with product norms and \(\sin(r/2)\)–angle comparison proves this local form, before summing links. Each face appears only a bounded number of times by local geometry. In particular on all admitted fields \(r_e\) lies in a uniform principal chart strictly below \(\pi\). This local rather than only extensive version of coercivity is indispensable.

Use periodic cell sup-distance, so balls of radius \(L\) contain at most \(C(L+1)^4\) free link coordinates. Each true plaquette entry is a product of at most a fixed \(K\) exponents \(e^{R_j u_{e_j}}\) with fixed isometric signs/conjugations \(R_j\); this uses that any locally dependent solved edge is the inverse ordered product of two free links times the fixed coarse link. The ideal reference \(U^0\) is exactly flat, so moving its fixed factors to the right leaves identity. No expansion of the physical Haar density is used. Fix a range \(b\ge1\) such that all constituents \(e_j\) of a face word are within cell distance \(b\) of its face anchor, and all faces in \(A_e\) within \(b\) of the coordinate. All multiplicities and incidence constants are independent of box size and of flat holonomy.

## Local contraction preserving the actual support

For a threshold \(0<\delta\le\delta_0\), declare a free coordinate bad if \(r_e>\delta\). Join two bad coordinates at cell distance at most \(2L+4b+1\) (include different coordinates of the same cell). \(L\) below is a large fixed number independent of volume, coupling and threshold. Let \(C\) be one complete component of this graph. The distance \(\rho\) to its cell set is 1-Lipschitz. Define
\[
 a_s^*=\exp[-\eta(\rho_s-2b)_+],\qquad
 a_e=a_e^*\,1_{\rho_e\le L},\qquad
 \chi_e=1-(1-t_0)a_e
\]
with fixed \(t_0>0\) small, \(\eta>0\) small, \(L>6b\). The fixed-label mapping \(T_C\) scales only the independent coordinates \(u_e\mapsto\chi_e u_e\); solved links are reconstructed by the exact coarse product, not by independent scaling. It is injective on the initial principal chart and its Haar Jacobian is at least \(t_0^{3|B_L(C)|}\), since the radial Haar density ratio \(j(\chi r)/j(r)\ge1\) for \(j(r)=(\sin r/r)^2\) on that chart. The number of altered bare links or affected faces is \(O((L+b+1)^4|C|)\).

Every changed face belongs to one of two cases. If a constituent is bad, it belongs to \(C\) by the enlarged connectivity radius, and all constituents are at distance at most \(2b\), hence share \(\chi=t_0\). Choosing \(Kt_0 \sup r_e<R_{\rm col}/4\) makes the new face angle at most \(R_{\rm col}/4\), where \(R_{\rm col}\) is the exact positive collar radius. If no constituent is bad, all original and altered local free logs are bounded by \(\delta\), so its new angle is at most \(K\delta\le R_{\rm col}/4\). Faces with no changed coordinates are *identically* unchanged. This is an endpoint argument; it never interpolates a field through the nonconvex hard collar. At any changed face the ratio of old collar factor to new is at most \(w(1)/\inf_{\theta\le R_{\rm col}/4}w(\theta)\), whether or not the old value approached zero. The exact hard coarse products, torons, normalized Haar coordinates and AP signs are retained.

## Exact energy saving

Let \(P_I\) consist of faces with \(\rho_p\le L-b\); all their word coordinates lie within the region of untruncated weights. If the face has no bad constituent, put \(t=1-(1-t_0)a_p^*\). The claims below hold in any fixed norm-equivalent SU(2) convention, with absolute constants:

* For the small good word, \(g(s)=\log\big(\prod_j e^{sR_j u_{e_j}}\big)\) is smooth for \(s\in[0,1]\) because each word stays within \(K\delta_0\). Each first/second differentiated term bounds \(g''(s)\) by \(C\sum_jr_{e_j}^2\) using the fixed finite word bound and bounded log derivatives on that small compact ball. The elementary interpolation bound
  \[
  |g(t)-tg(1)|\le\frac12 t(1-t)\sup_{s\in[0,1]}|g''(s)|
  \]
  follows by the one-dimensional Green representation (applied componentwise or in norm). Thus the error is \(C\delta a_p^*(\sum_jr_{e_j}^2)^{1/2}\). Perturbing the scaling individually from \(t\) to \(\chi_e\) changes the logarithm by at most \(C (e^{\eta b}-1)a_p^*(\sum_jr_{e_j}^2)^{1/2}\); this is the mean-value estimate for the finite small word and the linear taper itself. No large field is interpolated in this estimate.
* For the radial Wilson chord, \(\sin^2(\omega/2)-\sin^2(t\omega/2)\ge\frac12(1-t^2)\sin^2(\omega/2)\) on these angles. Also \(|\nabla E|\lesssim|\log U|\) on the small ball, so the preceding log errors cost at most
  \[
  C\big(\delta+(e^{\eta b}-1)\big)a_p^*\sum_{j}r_{e_j}^2 .
  \]
  Thus the saving is at least \(c a_p^*E_p\) minus this cost, with \(c>0\) uniform for \(t_0<1/2\).
* If the face has a bad constituent, \(a_p^*=1\), all its factors are scaled by \(t_0\), and product telescoping gives \(E_p(T_C U)\le C t_0^2\sum_j r_{e_j}^2\). Thus its saving is at least \(c E_p-Ct_0^2\sum_j r_{e_j}^2\). This does not use smooth interpolation in the original hard core.

Use \(W_I=\sum_{p\in P_I}a_p^*E_p\). For any \(e\) with \(\rho_e\le L-2b\), all its fill faces are in \(P_I\) and their weights compare multiplicatively by \(e^{\eta b}\). Equation (1) and bounded incidence give
\[
 \sum_{\rho_e\le L-2b} a_e^*r_e^2\le C_1e^{\eta b}W_I,\qquad
 \sum_{e\in C}r_e^2\le C_1e^{\eta b}W_I.
\tag{2}
\]
The multiple occurrences of a given coordinate in the good/hard word costs above are also bounded by local incidence. Costs involving coordinates with \(\rho_e>L-2b\) are supported only in the bounded-width terminal shell; all such coordinates are good and \(a_s^*\le \exp[-\eta(L-4b)]\) at the relevant sites. Including the exterior-layer faces \(L-b<\rho_p\le L+b\), their total energy *increase* is at most \(C\delta^2 |C|(L+b+1)^4\exp[-\eta(L-4b)]\). Indeed perturbed factors differ relatively by \(O(a_e^*r_e)\) when the taper jumps to zero, and the energy differential of a good finite word is proportional to its small original/new angle. Faces further out are unchanged.

First take \(t_0\) small to absorb hard costs in (2) and to enter the strict collar, then \(\eta,\delta_0\) small to absorb good costs, and finally \(L\) large enough that the terminal shell cost is negligible relative to \(\sum_C r_e^2\ge\delta^2|C|\). All choices are fixed, in that order, and independent of the actual threshold \(\delta\le\delta_0\), of \(\beta\) and of the torus. Consequently
\[
 S_W(U)-S_W(T_CU)\ \ge\ c_1\sum_{e\in C}r_e^2>0.
\tag{3}
\]
This proof permits initially arbitrary admitted fields, including arbitrarily pinched lens exteriors. In particular it does not assert forbidden joint geodesic convexity of the exact compact support. The local radius estimates remain true on small tori with periodic distance (some shells may be empty).

## Positive full lifted Pf comparison with no volume or interpolation loss

For two physically admitted endpoints differing on \(k\) physical fine links,
\(\|H_U-H_V\|_1\le Ck\) because Wilson \(H\) has a bounded local finite-rank contribution per link. The two-endpoint resolvent representation of \(\operatorname{sign} H_U-\operatorname{sign}H_V\) gives
\[
 \|\operatorname{sign} H_U-\operatorname{sign}H_V\|_1
 \le \tfrac1\pi\int_{\mathbb R}
 \|(H_U-is)^{-1}\|\,\|(H_V-is)^{-1}\|\,ds\;\|H_U-H_V\|_1
 \le Ck
\]
by the true uniform \(H\) gap at each endpoint. Locality of the true \(Q\) gives the same trace-norm estimate for \(Q^TQ\) difference. The matrix affine segment between lifted \(L_U,L_V\) remains coercive although it need not arise from any admitted gauge field. Integrating the determinant logarithm gives the exact norm bound
\[
 |\log \operatorname{Pf}(C L_U)-\log\operatorname{Pf}(C L_V)|
 \le \|L_U-L_V\|_1/(2c_*)\le Ck.
\]
Just use \(\log|\det|\) on the complex segment; both actual Pf endpoint signs are positive. This is **only** an endpoint estimate and introduces no spurious Pf curvature, no holonomy conditioning, and no physical gap assumption. Combining action, collar and Haar Jacobian:
\[
 \frac{\rho(U)}{\rho(T_C U)\,\mathrm{Jac}(T_C)(U)}
 \le \exp\left[C_2 |C|- c_2\beta \sum_{e\in C}r_e^2\right].
\tag{4}
\]
For each fixed \(C\), integrate over its event and compare to the actual normalized law over the injected image, with no denominator besides the original \(Z\). Expanded components have disjoint altered supports *and* face-word neighborhoods, hence combined surgeries are injective for each fixed labeled family, retain the actual collar, and have exactly additive action savings. Pf trace-norm cost is still additive in the number of altered links by the same endpoint argument, not an independence assumption.

## Rooted animals and thermal energy moments under the entire actual fiber

The enlarged adjacency graph has large but finite uniform degree. The number of size-\(n\) connected animals containing one specified anchor is at most \(\Delta^{2(n-1)}\) by a rooted depth-first encoding; the exponent is independent of volume. Thus, for \(\beta\delta^2\) above a fixed threshold, (4) and (3) give a uniform true single-link tail \(C e^{-c\beta\delta^2}\) and similarly a joint tail for all prescribed \(k\) links being bad.

More importantly, take the actual moving threshold \(\delta^2=A/\beta\) with fixed \(A\) sufficiently large and \(\beta\ge A/\delta_0^2\). For any fixed prescribed set \(K\) of \(k\) free coordinates, if
\(\beta\sum_{e\in K}r_e^2\ge Ak+y\), \(y>0\), collect exactly the complete bad components intersecting \(K\). Their union \(C_\Sigma\) has total size \(n\) and satisfies
\[
 \beta\sum_{e\in C_\Sigma}r_e^2\ge\max\{An,y\}.
\]
For each family choose the least member of \(K\) in each intersecting component, then enumerate its components by increasing representative. There are at most \(2^k\) possible anchor sets, at most \(2^n\) compositions of total size, and at most \(\Delta^{2n}\) choices of rooted animals. Count only legal disjoint families or overcount them; the estimate for any legal family comes from its exact simultaneous surgery. Splitting the action penalty in half and choosing \(A\) large enough to sum over \(n\) yields
\[
 \nu_\beta\left(\beta\sum_{e\in K} r_e^2\ge Ak+y\right)
 \le C e^{Ck-cy},\qquad
 \mathbb E_{\nu_\beta}\exp\big[c'\beta\sum_{e\in K}r_e^2\big]\le e^{C' k}
\tag{5}
\]
for some \(0<c'<c\), independent of size of ambient torus, \(K\), and \(\beta\). Constants may be enlarged to cover the fixed bounded-\(\beta\) range using the pointwise compact cap. No source factors were replaced: (5) is on the exact lifted normalized gauge law that integrates the unchanged gauge-dependent C04 quadratic entries. Bounded source-marked tails follow with their genuine prefactors; arbitrary reweighted gauges need their own estimates.

On a radius-\(R\) block the probability of violating a fixed small boundary-energy requirement is now \(\le \exp(C(R+1)^3-c\beta)\), not the previous \(\log^3\beta/\beta\) at logarithmic radius. This supplies actual local rare defects and real exterior transmission estimates for good charts. It does not by itself imply multiblock/rooted exponential covariance at all distances, does not extend to a curved coarse output without new true local fills and an energy comparison, and does not close C07. The pointwise nonconvexity and worst-case TV pinching results remain valid.
