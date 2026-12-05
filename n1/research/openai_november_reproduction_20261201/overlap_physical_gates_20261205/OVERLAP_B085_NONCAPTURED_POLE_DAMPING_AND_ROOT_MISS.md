# Detector-free cofactor damping, literal clover telescope, and an actual AP root miss

Original #325 massless overlap and AP, literal separated probe and spatial-summed centered S/T clovers, smooth Wilson-plus-w, original normalized physical \(T_b\) top body. Same trajectory, no alternate Ward denominator. This note gives exact noncaptured-pole bounds with explicit comparison factors and a native configuration showing why those factors cannot be omitted. No ambient probability lower or global ratio is established.

## Canonical physical Pf damping using the remaining paired singular factors

For nonsingular \(D\), \(D^{-1}=I+iK\) with \(K\) Hermitian, chirality odd and invariant under the native charge antiunitary \(J^2=-1\). Thus every nonzero K spectral sign has even multiplicity, paired with the opposite sign by \(\gamma_5\). A given singular value \(\sigma<1\) of D therefore occurs in true Clifford/Kramers quartets. For \(D_m=m+(1-m)D\), the GW circle gives on the original eigenspace
\[
 |m+(1-m)\lambda|^2=\sigma^2+m^2(1-\sigma^2).
\]
The physical oriented mass Pf is even and nonnegative; its factors are exactly these positive quadratic contributions (with their paired multiplicities). In a low cluster \(\Pi\) of rank \(d\ge4\) with all singulars at most \(s\le1/2\), one actual inverse singular pole removes one pair only. For \(0<m\ll1\), a direct determinant factor comparison yields
\[
 |p_D\,u^\ast D^{-1}\Pi v|
 \le C m^{-1}\min(1,Cs/m)^{d/2-1}p(D_m)
      \|\Pi u\|\|\Pi v\| .
\]
Assume fixed d or keep the finite powers and constants shown. This inequality is independent of whether the actual root P captures any low modes. It is an exact pointwise bound on the raw separated cofactor, extends through the actual singular strata (two-source coefficient zero by untwisted index and quaternionic saturation), and uses a genuine physical mass deformation \(D_m\), not an additive high-mode mass replacement.

Use the original literal clover translation averaging (previous note): for each field \(V^{-1}\sum_y\|\Pi u_y\|\|\Pi v_y\|\le C d/N\), by actual single-site probe and full spatial sink incidence. The total original raw numerator is exactly its translated average before this decomposition, with fixed actual top P; we do not claim translation equivalence of the individual event. With \(p(D_m)\le p(A_m)\), this gives on any such low-cluster event
\[
 \frac{\text{integrated averaged low raw piece}}{Z_{\rm top}(0)}
 \le C\frac{d}{Nm}\min(1,Cs/m)^{d/2-1}
        \frac{Z_{\rm top}(m)}{Z_{\rm top}(0)}.
\]
Here both \(Z_{\rm top}\) are the actual same-family positive top integrals. A uniform upper for this ratio is a substantive missing ambient input. At available conditional micro comparison \(m\asymp N^{-2}\), even a bounded ratio only suppresses \(d=8\) poles with \(s=o(N^{-7/3})\) by this detector-free inequality; the physically historical \(\kappa=N^{-1}\) charged AP pole has \(s\asymp N^{-2}\). This explains the scale gap rather than declaring the amplitude large. Localized missed modes can improve the row factor: if the low subspace is supported on at most M sites per fine time slice, the spatial Cauchy step gives \(C d\sqrt M/N^{5/2}\) instead of \(C d/N\), so the same finite conditional micro comparison suffices for \(M=o(N)\) even without the thin-factor gain. For approximate localization, retain the explicit slice tail in the norm; no localization of actual ambient misses is assumed.

A more local exact positive majorant augments only a true quartet. Choose a Borel family of orthogonal \(\Gamma,J\)-closed rank-four spectral quartets \(\Pi_j\) inside the low cluster (accidental larger degeneracy can be partitioned in a compatible eigenbasis). For \(A=D+\tau P\),
\[
 p_D/\sigma_j\le(\sigma_j/\rho^2)\,
  \mathrm{Pf}(C(D+\rho\Pi_j))
 \le (\sigma_j/\rho^2)\,\mathrm{Pf}(C(A+\rho\Pi_j)).
\]
Indeed the quartet Pf ratio is at least \(1+(\rho/\sigma_j)^2\) by the GW-circle real part, and the second step is monotonicity under the compatible positive P shift on an accretive matrix. Thus at \(\rho=\tau\asymp1/N\) the same original averaged clover readout is bounded by
\[
 C\,\mathbb E_{\rm true~top}
    \sum_j (N\sigma_j)\,
       \frac{\mathrm{Pf}(C(A+\tau\Pi_j))}{\mathrm{Pf}(CA)} .
\]
Rank per augmentation is at most four, regardless of all other microscopic near modes. This is an exact relative-cofactor criterion independent of detection, not an automatic constant; the positive ratio measures precisely the otherwise hidden poles. Choosing a field-dependent smaller \(\rho\) to cap that ratio can cost \(1/\rho^2\), and if the original top misses the mode then choosing \(\rho\asymp\sigma_j\) gives no damping. Do not attempt to compare the global additive \(A+\rho I\) Pf with the true \(A_m\) by dropping the factor \((1-m)^{6V}\): that costs \(\exp(O(Vm))\) and spoils the micro scale. Finite rank or the physical mass factors above avoid that error.

## Spatial-zero clover telescope is exact only in the stated linear channel

On a temporal-only variation of a flat uniform temporal toron with spatial links identity, the first variation of \(F_{ij}\) is zero. Each positive \(4i\) clover loop has a forward and a backward temporal step, with the two varied temporal variables separated by one spatial site; their coefficients are opposite and their adjoint conjugating reference time power coincides within each translated loop. Consequently the full literal spatial sum at each time is exactly zero at first order, even before the original centered clock; the charged reference low wave is spatially constant so it supplies the same factor at those sites. This is true for each of the actual two centered slices and their complete four-plaquette clover. It does not apply to a time-dependent spatial perturbation, whose electric response is a real temporal difference, or assert nonlinear spatial cancellation. The symbolic toron-conjugation power was retained in the verifier. The earlier actual small-angle conditional refinement thus remains valid, but no comparable ambient nonlinear telescope is inferred.

## Actual admissible root miss at the historical AP scale, negligible action

Fix \(b\asymp N\) with the actual terminal block dimensions fixed, and the flat AP-compensating temporal toron with effective \(\kappa=N^{-1}\), so the eight charged low singulars are \(\asymp N^{-2}\) at reference. In every terminal block let \(L=b/3\). Along the **first coordinate carrier** from its top root, insert small Cartan phases only in the tails of the three macrosegments ending at \(x_1=L,2L,b\), with transverse coordinates at that root. In each tail distribute its angle over \(w\asymp N^{1/3}\) spaced microscopic links with fixed spacing, hence total physical tail width \(O(w)\). Choose accumulated fundamental phases \(0,\pi/3,2\pi/3,0\) at the four segment endpoints, so the adjoint charged phases at the three child roots are \(1,\omega,\omega^2\), \(\omega=e^{2\pi i/3}\), and the full coarse product is unchanged. Choose the common Cartan consistent with the temporal toron. All other links remain reference. Directions other than first, and all terminal temporal products, are unchanged. The modified plaquettes are genuine, their angles \(O(1/w)\), and the total Wilson deficit and smooth w logarithmic cost are \(O(1/w)\) since the number of terminal roots is fixed. The exact admitted support holds for large N and \(\beta/w\to0\).

The true coordinate-monotone expanded root path of every leaf with x1 away from the terminal w-tail of its child sees EXACTLY its child phase and no lower-branch contamination from these edits: all lower path coordinates stay inside the child and cannot reach the upcoming tail. Before the first-axis move at the top level all transverse coordinates are those of the parent root. The exceptional fine fraction is \(O(w/N)\). Therefore the original root mean of a charged reference low wave has norm \(O(w/N+\kappa)\): the equal child fractions with phases \(1,\omega,\omega^2\) cancel and the effective AP wave varies by only \(O(\kappa)\) within the coarse block. This is not an arbitrary alteration of Q but the actual nested gauge product transport with fixed coarse product.

The physical near-zero AP cluster survives these edits. For clarity remove the finitely many reference resonant shifted AP modes in the free high resolvent. On the remaining grid the high kernel and its inverse-square Gram are bounded by \(C(1+d)^{-3}+CN^{-3}\), \(C(1+d)^{-2}+CN^{-2}\), respectively, by the same dyadic AP Fourier summation-by-parts (on shells \(|p|\asymp 2^j/N\), each derivative contributes the inverse shell scale; the removed shifted resonant modes leave the first shell at distance \(c/N\)). These estimates persist for spectral parameter \(|z|\le c'/N\). Restricted to the finite number of spaced one-dimensional edit lines, the inverse-square endpoint Gram has bounded row sum. With the actual Wilson gaps and exact local sign-resolvent difference, the high relative inverse perturbation is \(O(1/w)\) in operator norm: place the reference high inverse on the left, use the just bounded endpoint Gram, and the finite-range link perturbation diagonal with angles \(O(1/w)\). Thus the true high compression inverse has norm \(O(N)\). Entrywise \(\Delta D\) is exponentially localized on both ends near edits with amplitude \(O(1/w)\) per mark by the Wilson sign contour. Between normalized flat low waves the low-low perturbation is \(O(N^{-4})\) (their point amplitudes \(N^{-2}\) and total angle sum O(1)); the low-high operator is \(O(N^{-2}/\sqrt w)\) by the disjoint/spaced edit endpoint squares. The low Schur perturbation is \(O(N^{-4}+1/(wN^3))=o(N^{-2})\); standard finite Schur minmax on the low disk thus gives the actual eight low singulars \(\asymp N^{-2}\), and normalized low eigenspace projection difference \(O(1/(N\sqrt w))\) from the high equation. No top inverse is used to infer this physical low cluster.

Consequently the actual original root projection satisfies
\[
 \|Q\Pi_{\rm true}\|\le C(w/N+\kappa+1/(N\sqrt w))=O(N^{-2/3}),\qquad
 \tau\|Q\Pi_{\rm true}\|^2=O(N^{-7/3})\ll N^{-2}.
\]
Its true compressed low inverse contribution \(\|\tau Q\Pi D^{-1}\Pi Q^\ast\|\le Cw^2/N=o(1)\), while the high term is uniformly bounded. The original rank-fixed top ratio \(p_A/p_D\) stays bounded above and below, so it does **not** damp this historical-scale charged AP quartet. These are actual admitted configurations at the specified bare trajectory, with exactly unchanged terminal coarse products and vanishing Wilson action excess; a pointwise guarantee of capture from coarse holonomy, plaquette smallness, or pressure is false. This construction does not claim significant ambient probability, nor a large original clover contraction: for its sparse edited links the literal curvature may vanish at a particular chosen origin or be small. The actual source averaging and finite-rank cofactor criteria above are needed even after this obstruction.

Verifier: check_clover_telescoping_root_miss.mjs (144 symbolic temporal-clover conjugation-power telescopes, 73,224 exact nested-root sampled leaf paths outside tail sets, and 49 integer scale comparisons). The verifier checks discrete identities/scales, not the full physical spectrum or gauge population.


Audit scope on singularities: vanishing of the actual untreated physical two-row coefficient uses the untwisted adjoint index divisible by four **and** the even dimensions of both chiral kernels (native quaternionic structure), so any nonempty actual physical kernel has at least four independent slots. A generic C-compatible matrix with only two zero slots need not have vanishing two-row cofactor. None of this automatically applies to differentiated/higher source insertions.

Audit spectral detail in the actual root-miss construction: take the Hermitian \(H_D=\gamma_5 D\), so \(H_D^2=D^\ast D\). The reference low cluster and high subspace are its actual Riesz splitting; the perturbation \(\gamma_5\Delta D\) obeys the same bounds. On a circle at radius \(c/N\) separating low from high (with c smaller than the high reference gap), the high-complement resolvent is bounded by \(CN\) as shown by the relative endpoint estimate. The low Schur differs from \(H_{D,f,\ell}-z\) by \(O(N^{-4}+1/(wN^3))\); a finite-dimensional Schur homotopy on the circle preserves the actual low Riesz rank. On real low eigenvalues this same Schur perturbation locates their magnitudes at \(\asymp N^{-2}\). From the true high-block equation for each normalized low eigenvector, the high component is \(O(N\cdot N^{-2}/\sqrt w)\); finite rank then gives the stated norm of its Riesz projection difference. Thus the Q drift estimate uses the true singular subspace, not an unproved nonnormal eigenspace stability.
