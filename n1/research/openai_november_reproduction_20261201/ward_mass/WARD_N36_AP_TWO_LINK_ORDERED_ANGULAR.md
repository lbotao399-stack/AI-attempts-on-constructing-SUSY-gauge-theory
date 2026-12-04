# N36 heavy angular response with two clock-separated AP links

This is a two-link extension of WARD_N36_AP_SEAM_ANGULAR_RESPONSE.md. Keep \(N=36\), \(m=-1/2\), the same flat exterior and the original antiperiodic Wilson Fourier inverse \(G\). Vary only the oriented temporal links at spatial coordinate \(\boldsymbol0\) from time 35 to 0 (link \(A\)) and time 11 to 12 (link \(B\)). Use rotation angle coordinates \(\theta,\varphi\) in the **adjoint** link matrices, \(R_A=\exp(\theta L_n),R_B=\exp(\varphi L_p)\), \(L_n v=n\times v\), with \(n=e_0,p=e_1\) the orthogonal color axes. Take ordered fixed coordinate pins \(b=(t=12,\mathrm{spin}=0,p)\) and \(c=(t=0,\mathrm{spin}=1,n)\), both at \(\boldsymbol0\). We use the oriented vacuum and cofactor normalized by the original **flat** Pfaffian. The fixed color projections can equivalently be contracted after identifying the two axes by the declared flat spatial and temporal reference color frame; no gauge-integrated claim follows.

For each link choose endpoint order (destination, origin). The two link derivatives have the form \(W_A=a\otimes L_n,\ W_B=b_*\otimes L_p\). Their nonzero off-diagonal spin-site blocks are, with \(P_\pm=(1\pm\gamma_0)/2\), \(a_{12}=-CP_+\), \(a_{21}=CP_-\); \(b_*=-a\) in its own ordered endpoints. The relative minus is essential: the seam has the AP sign, while the second link is an ordinary interior hop. Distinguish the spin-site block \(b_*\) from the pin label \(b\).

Write \(M=M_{\rm flat}+W\). Since the flat inverse is color scalar, its pin value for \(p\perp n\) vanishes. Each first Pfaffian derivative is zero by trace of a color generator, and first open-line derivatives vanish because \(p^TL_nn=p^TL_p n=0\). The mixed raw cofactor coefficient is consequently just the second open-line derivative in the free inverse expansion, with both orderings retained until color contraction:
\[
 (G W_A G W_B G)_{bc}+(G W_B G W_A G)_{bc}.
\]
The mixed Pfaffian derivative times the flat pin vanishes, independently of its value (its trace factor is in fact proportional to \(n\cdot p\)). The orderings are not interchangeable:
\[
 p^T L_n L_p n=1,\qquad p^T L_p L_n n=0.
\]
For general unit axes this first number is \(1-(n\cdot p)^2\) and the second is still zero.

The independently outward-rounded sums of the corresponding *spin-site* slots over the full spatial Fourier mesh and AP frequencies are
\[
 -6.1853234162355825\,10^{-19}< (G a G b_* G)_{bc}^{\rm spin}<-6.1853234162355815\,10^{-19},
\quad
 (G b_* G a G)_{bc}^{\rm spin}\in(3.39922767654300,3.39922767654302)10^{-9}.
\]
Despite the much larger reversed spin-site route, projection onto the two link axes kills it exactly. The native ordered zero of the first-order terms and the opposite scale of the two ordered second-order terms make this a useful regression for the signs and orientation in selected-block solvers. The coefficients are derivatives in adjoint angle, not fundamental half angle.

The pins are coordinate pins, **not native gluino-glue marks**. In this two-link arrangement, the clover at the spatial column through either link cancels between its opposing spatial leaves; an off-column electric clover requires nonzero spatial Fourier displacement. No full current insertion, shell-integrated endpoint sign or assessment claim is made.
