# N36 two-link angular conditional average: the oriented Pfaffian contributes at leading order

Use the exact N36 heavy setup and the two temporal links of WARD_N36_AP_TWO_LINK_ORDERED_ANGULAR.md. Hold the **adjoint angles** \(\theta,\varphi\) fixed, and independently Haar-average their two axes \(n,p\in S^2\). For the two active links all other links are fixed flat; the two temporal links share no plaquette, so the original Wilson weight is constant on these two independent latitude fibers. Retain the same AP seam and oriented Pfaffian normalized by its flat value.

At the two coordinate pins used in that note replace fixed color components by \(\sin\theta\,n\) and \(\sin\varphi\,p\), respectively: these are the axial vectors of the actual antisymmetric parts of the adjoint matrices. This is still a coordinate model of a source, not the signed, off-column electric-clover sum. Let \(z=n\cdot p,\ g=G_{\rm flat}^{\rm spin}(12,0)_{0,1}\), and \(A=G a G b_* G\) for the surviving ordered open spin slot. Define \(V_{AB}=\operatorname{tr}_{\rm spin,endpoint}(G_{BA}aG_{AB}b_*)\). The trace on the spin-endpoint space includes the two endpoint times of the appropriate links; no angular average is implicit.

The raw \(\theta^2\varphi^2\) coefficient on the angle-polarized coordinate pins is
\[
 A(1-z^2)+g V_{AB}z^2.
\]
Indeed the two link-axes contractions give \(p^TL_nL_p n=1-z^2\) and \(p^TL_pL_n n=0\). In the vacuum ratio the first derivatives vanish by \(\operatorname{tr}L_n=0\); the mixed derivative of the log Pfaffian is
\(-\frac12\operatorname{Tr}(GW_AGW_B)=V_{AB}z\), using \(\operatorname{tr}L_nL_p=-2z\). Multiply by the bare pin \(gz\). Individual angular signs can be absorbed by axis inversion, so the independently averaged result is even in each angle. If either link is flat, the average after removing the explicit mark in that angle is odd in the corresponding unused axis. Analyticity around the flat point and the explicit sine factors therefore make \(\theta^2\varphi^2\) the first possible joint term.

After independent axis averaging, \(\mathbb E z^2=1/3\), so the coefficient is \((2A+g V_{AB})/3\). The outward N36 calculation gives the respective open and vacuum contributions
\[
 \frac{2A}{3}\simeq-4.123548944157055\,10^{-19},
 \qquad
 \frac{g V_{AB}}{3}\simeq-8.247097888314110\,10^{-19}.
\]
Their sum is strictly negative, in \((-1.237064683247117,-1.237064683247116)10^{-18}\). Thus on this restricted native-action latitude fiber the leading marked coordinate coefficient is nonzero and has substantial signed vacuum response; dropping the Pfaffian changes its magnitude by a factor of three here. Dividing by the average latitude Pfaffian does not change the leading angular coefficient since the mark vanishes to higher order and the flat normalized vacuum is one.

The two coordinate pin locations remain on the active spatial column where the actual electric clover cancels. This result is a check for angular/Pfaffian calculations, not a physical Ward reading or endpoint sign.
