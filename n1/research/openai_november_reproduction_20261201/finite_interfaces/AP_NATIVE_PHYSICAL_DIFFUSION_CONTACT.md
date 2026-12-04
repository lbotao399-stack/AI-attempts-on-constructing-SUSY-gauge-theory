# Contact separation at native AP physical diffusion

Use the absolute matching cofactor bound of the [full strict pole strip](AP_NATIVE_FULL_POLE_CONTACT_HEAT.md) with the original signed \(Z_m\), bounded gauge-coefficient suprema and fine unitary heat transports. Keep the full periodic max-coordinate metric \(d_\infty\) (a temporal-only test is also possible but has weaker contact counting). At a fixed final row tuple of even grade \(K\), draw an edge when \(d_\infty\le\ell_N\). Define its contact sector to be the tuples all of whose proximity components have even cardinality. Subtract those coefficients from the **actual** transported source, keeping the remaining AP path signs, gauge products and Grassmann ordering.

If there are \(q>0\) odd components, \(q\) is even and every matching contains at least \(q/2\) intercomponent edges. Their lengths exceed \(\ell_N\), so \(L_*\ge q\ell_N/2\). The same entrywise scalar-path majorant now gives, without any restriction on the heat time,
\[
 |\mathcal I(\mathcal S_{\rm residual})/Z_m|
 \le e^{-\alpha\ell_N}\sum_K L_K(d_{\rm int}\sqrt C)^K .
\]
Duplicate actual Grassmann coordinates vanish in the original evaluation. At fixed strict pole margin, \(\alpha\gtrsim1/\log N\); taking \(\log^2N\ll\ell_N\ll N\) suppresses this residual against all fixed polynomial rescalings if the coefficient majorant grows at most polynomially. For grade two this is literal removal of the overlap zone. For higher grade one should not equate this parity projection with a universal local counterterm. Extra contact vertices introduced by exponentiating a source must either be included before the proximity test or be controlled by a separate pair-path bound. Untracked quadratic edges may connect the components.

There is also an **unsplit** estimate at fixed even \(K\) when every row undergoes full four-dimensional scalar-dominated diffusion for time at least \(aN^2\), \(a>0\). The scalar kernel is bounded by \(C_a N^{-4}\) by finite torus Fourier positivity and \(1-\cos(2\pi j/N)\gtrsim j_{\rm centered}^2/N^2\). For any matching, endpoint sums factor into pairs and each pair costs at most
\[
 C_a N^{-4}\sum_z e^{-\alpha d_\infty(0,z)}\le C'_a(N\alpha)^{-4}
\]
as \(0<\alpha\le1\). Majorizing \(e^{-\alpha L_*}\) by the sum over all matchings gives
\[
 |\mathcal I(\mathcal S_K)/Z_m|\le L_K(d_{\rm int}\sqrt C)^K (K-1)!!
       [C'_a(N\alpha)^{-4}]^{K/2}.
\]
This is \(O(L_K(\log N/N)^{2K})\); for \(K=2\) it implies decay under \(N^3\) rescaling if \(L_2\) is bounded. No \(N^4\)-rescaled cancellation follows. Diffusion in only one direction does not have the four-dimensional kernel bound; using temporal distance instead incurs only one power per matched pair.

Indeed a flat AP control can be nonzero at \(N^4\) despite *purely onsite* bare covariance. For \(C_{x\alpha,y\beta}=\delta_{xy}J_{\alpha\beta}\) (fixed nonzero antisymmetric \(J\), identity on color), real symmetric native AP heat gives \(H_s C H_s^T=J H_{2s}^{\rm AP}\). At \(s=aN^2\) and temporal separation \(N/3\) with coincident spatial coordinates, \(N^4H_{2s}^{\rm AP}\) tends by dominated Fourier sums to a nonzero kernel: the temporal limit from time zero is even, zero at \(\pm1/2\), and equals the positive Dirichlet heat solution on the open half-cell with a centered delta. The parity subtraction removes this control identically. The control is not a Wilson–Majorana covariance calculation and says nothing about its interacting contact's magnitude.

[Exact proximity-geometry replay](check_ap_native_physical_diffusion_contact.mjs).
