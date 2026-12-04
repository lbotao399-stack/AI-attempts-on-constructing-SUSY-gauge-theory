# Native pivot equipartition with explicit exterior Pfaffian correction

Use the eligible original good AP pivots of RG_NATIVE_WILSON_PLAQUETTE_TANGENT.md: each full single-link completion is accretive, the Wilson link density is \(e^{ks}\), staple length \(r\ge r_0>0\), \(k=\beta r\), and \(s\) is the unit-staple coordinate with anchor \(s=1\). Write \(z=1-s\), and \(p\) for the original positively oriented Pfaffian on this chart at the same bounded positive onsite marks. The observed Wilson **innovation energy** in this fiber is \(rz\). Its conditional expectation integrates with the exact full Pfaffian and the same exterior.

## Uniform coefficient on the actual exterior

Write \(\theta=\arccos(1-z)\), \(U=\exp_{\rm anchor}(\theta n)\), \(n\) uniform on the tangent \(S^2\). The original conditional density of \(z\) is proportional to \(e^{-kz}z^{1/2}(2-z)^{1/2}\overline p(z)\), where the bar averages over \(n\). The fixed rank link derivative and bounded compressed inverse give uniform bounds through four tangent derivatives on \(p(U)/p(a)\), \(a\) the anchor, as well as bounded upper/lower ratio globally (bounded oscillation of \(\log p\)). In the angular average the odd Taylor coefficients vanish exactly. Because \(\mathbf E n_i n_j=\delta_{ij}/3\) and \(\theta^2=2z+O(z^2)\),
\[
 (1-z/2)^{1/2}\frac{\bar p(z)}{p(a)}
   =1+c_\ell z+O(z^2),\qquad
 c_\ell=\tfrac13\frac{\Delta_{SU(2)}p}{p}(a)-\tfrac14.
\]
The remainder is uniform up to a fixed \(z<1\), and the remaining \(z\)'s contribute exponentially small Laplace tails. For a positive radial Gamma shape \(3/2\), numerator and denominator of the mean have respective relative linear corrections \((5/2)c_\ell/k\) and \((3/2)c_\ell/k\). Hence
\[
 \mathbf E_\ell[rz]
  =\frac{3}{2\beta}
   +\frac{\frac12(\Delta p/p)(a)-\frac38}{\beta^2 r}
   +O(\beta^{-3}).
\]
There is no dropped fermion term: \(\Delta p/p=\Delta\log p+|\nabla\log p|^2\) in the actual exterior and source at \(a\). It is computed by finite-rank same Pfaffian derivatives, not by a quenched or flat Pfaffian. The leading deterministic term gives zero exterior covariance exactly. For a fixed source row \(f_x\) with original good \(L^2\) fluctuation \(O(\beta^{-1/2})\), the exterior conditional-mean contribution is therefore \(O(\beta^{-5/2})\) per pivot, or \(O(\beta^{-7/2})\) after subtracting the displayed explicit exterior correction from the innovation reading. With an \(\ell^1\) profile multiply by its norm; this does not give an arbitrary bounded-profile estimate for the exterior term.

## Differentiate the physical source before the average

For one mass mark \(\partial_x\) at \(x\), \(\partial_x[p(U)/p(a)]=[p(U)/p(a)](f_x(U)-f_x(a))\). All positive-order tangent derivatives of \(f_x\) through order four are \(O(A_\ell^*)\): differentiate the native inverse under the finite rank pivot variation, with two external Green legs to \(x\) and bounded internal two-site compressed Green factors. The zeroth difference \(f_x(U)-f_x(a)\) has the same uniform bound by a bounded-length group path. Thus the differentiated angular Taylor remainder and the differentiated Laplace ratio remainder have the same \(O(A_\ell^*)\) factors, with \(A_\ell^*\) exactly the Green product majorant from the preceding bounded tangent proof. The conditional exact identity \(\partial_x \mathbf E_\ell[rz]=\operatorname{Cov}_\ell(f_x,rz)\) therefore yields
\[
 \operatorname{Cov}_\ell(f_x,rz)
 =\frac{\partial_x[(\Delta p/p)(a)]}{2\beta^2 r}
   +O(A_\ell^*\,\beta^{-3}),\qquad
 |\partial_x[(\Delta p/p)(a)]|\le C A_\ell^*.
\]
All differentiations are at fixed exterior and on a uniform common positive source neighborhood (one-sided at zero if necessary). The staple \(r,a\) is gauge-only and unchanged by the mass mark. Summing any bounded eligible links profile outside distance \(L\), use the original normalized good \(L^1\) estimate \(\mathbf E_{g}\sum_\ell A_\ell^*\le C\sqrt\beta e^{-cL/\beta}\) to obtain an actual contact-inclusive conditional response \(O(\beta^{-3/2}e^{-cL/\beta})\), with the displayed coefficient's summed error \(O(\beta^{-5/2}e^{-cL/\beta})\). This improves the earlier single tangent bound on this same innovation (or \(s\)) direction. Dipole/individual orthogonal directions are not asserted to obey this scalar radial estimate.

## Remaining exterior gauge observable

The exact summed original plaquette energy at a pivot is
\[
 \sum_{p\ni\ell}(1-\Re\operatorname{Tr}U_p/2)
   = r(1-s)+(n_p-r),\qquad
 n_p-r=\frac{\sum_{i<j}|S_i-S_j|^2}{n_p+r}.
\]
Here \(S_i\) are the oriented unit quaternion staples from the \(n_p\) adjacent plaquettes and \(r=|\sum_i S_i|\). The second equality is the quaternion norm identity; with unequal Wilson weights use \(n_p=\sum_i w_i\) and \(w_iw_j\) in the numerator. The honest exterior observable is this positive staple frustration, plus the explicitly smaller correction to innovation equipartition; the leading deterministic radial mode cannot contribute. The frustration is curvature-scale and no general \(o(\beta^{-1})\) bound or volume-summed covariance is inferred. Original signed mass–gauge expectations compare to the good relation with exponentially small absolute *undivided cofactor* errors; no quotient is used off good. No new score or Ward gate. Replay passed 10,233 exact sphere-angular Taylor and Gamma-ratio coefficient checks.
