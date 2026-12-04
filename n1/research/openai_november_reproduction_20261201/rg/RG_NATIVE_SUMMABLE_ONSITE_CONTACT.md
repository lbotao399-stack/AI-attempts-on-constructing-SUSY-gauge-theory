# Native summable onsite contact response

Use the original all-period strict good angular AP law with \(|m|=O(\beta^{-1})\), \(\beta=4\log N\), and real Majorana-compatible positive onsite marks of bounded total strength. Circulating currents and all mass normalizations remain unchanged; the conclusion concerns derivatives with respect to the specified onsite marks, not a Ward-current ratio. Let \(G=D^{-1}\) and \(H=W+\beta^{-1}\) on the good chart. For a fixed site \(x\), apply the free left/right cutoff parametrix from RG_NATIVE_TILTED_EXTERIOR_ONSITE_COVARIANCE.md, trial radius \(R=\lfloor\beta^{1/4}\rfloor\), to each of the finitely many spin-color inputs. Assume the other active marks are outside that support as in that result (or include the single compatible marked value at \(x\) in both free trials).

The exact residuals \(r=e_x-Du\), \(\ell=e_x^\dagger-v^\dagger D\) have \(L^p\) norm of their lattice \(\ell^{4/3}\) norms \(O_p(\beta^{-1/4})\); reference \(u,v\) have bounded \(\ell^2\) norms by 4d free Green decay. Good coercivity gives
\[
 \|G r\|_2\le C\sqrt\beta\,\|H^{-1/2}r\|_2
 \le C\sqrt\beta\,\|r\|_{4/3},
\]
and the same for the left solution, by the covariant scalar Sobolev bound. With \(W_\gamma=\exp(\gamma d(x,\cdot))\), \(\gamma=c/\beta\), the conjugated matrix differs from \(D\) in operator norm by \(O(\gamma)\) and keeps \(\Re D_\gamma\ge c'H\). Here \(d\) is the periodic graph distance, so neither the physical seam nor winding modifies this perturbation estimate. Both signs of \(\gamma\) are allowed. Since the residual/trial is supported within \(2R+O(1)\), its weighted norm costs \(e^{O(R/\beta)}=O(1)\). From \(Ge_x=u+Gr\) and its left version, the two \(L^p\)-law norms
\[
 \|W_\gamma G E_x\|_{\rm HS},\qquad
 \|E_x^\dagger G W_\gamma\|_{\rm HS}
\]
are \(O_p(\beta^{1/4})\). \(E_x\) denotes spin-color site embedding. Constants depend on the strip and mark strength cap but not the tested directions or volume.

In particular, let \(h_{xy}=-\tfrac12\operatorname{Tr}(G P_y G P_x)\) be the exact fixed-field mixed score derivative, with bounded local Hermitian \(P_y\). It uses one left and one right propagator, and Cauchy–Schwarz over all sites yields
\[
 \sum_{d(x,y)\ge L}|h_{xy}|
 \le C e^{-2\gamma L}\|W_\gamma G E_x\|_{\rm HS}
                             \|E_x^\dagger G W_\gamma\|_{\rm HS}.
\]
Its \(L^p\)-law norm is \(O_p(\sqrt\beta e^{-2c L/\beta})\), including \(L=0\). This is an actual non-volume bound summed over every lattice site in the original AP geometry.

To state the signed scope, let \(f_x=\partial_x\log p\) on good and choose the deterministic flat reference \(c_x\) of the native concentration theorem. The undivided centered cofactor combination
\[
 Q_{xy}=\partial_{xy}p-c_x\partial_y p-c_y\partial_x p+c_xc_y p
\]
is defined through all zeros. On good it is exactly \(p[h_{xy}+(f_x-c_x)(f_y-c_y)]\). For any bounded deterministic spatial source profile \(w_y\), the bad integrated \(Q\)-sum in original signed \(Z\)-units is at most \(\|w\|_\infty N^4\operatorname{poly}(\beta)e^{-c'\beta^2}\), by the original fixed-degree bad cofactor estimate; this is still exponentially small in \(\beta^2\). Good tilted/unmarked partition ratios stay \(O(1)\) under bounded total strength. Thus the full centered row, summed against arbitrary bounded weights supported away from \(x\) at distance at least \(L\), has exponentially localized contact \(O(\|w\|_\infty\sqrt\beta e^{-2cL/\beta})\) and only the projected fluctuation term left:
\[
 E_{\rm good}\!\left[(f_x-c_x)\sum_y w_y(f_y-c_y)\right].
\]
After subtracting the two true one-point means, the same decomposition yields the connected covariance and the contact term. In the presence of a frozen marked exterior, split the covariance by total covariance before using conditional pivot estimates. The argument does not bound the exterior covariance over all sites, e.g. a common long-wave mode would survive all separate single-site \(L^2\) concentration bounds. It does remove the volume factor from the entire fixed-field connected insertion and gives its precise physical range in the actual signed derivative decomposition. No score change.
