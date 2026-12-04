# Equal-action N36 same-field two-sided Ward determinant in one spatial-bond Cartan geometry

Keep \(N=36,m=-1/2\), the original AP temporal fermion seam, periodic gauge links, all \(\chi^E,\chi^B\) clover signs and the fixed source **time origin** 0. We sum both spatial sheets with common \(36^{-3}\), equivalently average the original point-source readings over the source spatial origin on this fixed field. We do not average the time origin or replace the \(11,12,13\) clocks by readings on different fields. All links are identity except one direction-one spatial link \(x=2\hat e_1\to3\hat e_1\), at time slices
\[
 (35,0,1,10,11,12,13,14).
\]
Its SU(2) link is \(q^{u_t}\), \(q=\cos\epsilon+\sin\epsilon\,n\), with one constant unit color axis \(n\), \(\cos\epsilon=399/401,\ \sin\epsilon=40/401\). The two ordered choices of \(u_t\) are
\[
 U^{(+)}=(-1,1,1,-1,-1,1,-1,-1),\quad
 U^{(-)}=(-1,1,1,-1,1,1,-1,-1).
\]
They differ at the one link at time 11. Both Wilson actions are exactly \(36(1-\cos\epsilon)+3(1-\cos2\epsilon)\) by the explicit plaquette enumeration (four purely spatial plaquettes per active link, and temporal differences at the same link). This equality does not assert equality of Pfaffian weights.

## Literal curvature and exact neutral AP inverse

Only \(F_{01}\), \(F_{12}\) and \(F_{13}\) are nonzero. At time \(t\), the electric curvature \(F_{01}\) equals \(n e_t/4\) at both spatial endpoints, where
\[
 e_t=\sin((u_{t+1}-u_t)\epsilon)+\sin((u_t-u_{t-1})\epsilon),\qquad b_t=\sin(u_t\epsilon).
\]
The oriented leaves in each \(1j\) plane, \(j=2,3\), give \(n b_t/4\) times the two-column profile
\((\delta_{x_1,2}+\delta_{x_1,3})(\delta_{x_j,1}-\delta_{x_j,-1})\prod_{k\ne1,j}\delta_{x_k,0}\).
This is a literal four-leaf sum, not adjacent-clock interpolation. All transports fix \(n\). The background's actual adjoint parallel transport acts as the identity on this common color line. Thus **every** physical insertion in this fixed field reads the exact free AP inverse in the neutral line, not a free approximation for the full sea. The Pfaffian with the charged sea is nonzero with its real flat orientation: along the interpolating angles the norm of the free inverse is at most two, and the total Dirac perturbation norm is at most \(4\sin\epsilon<.4\). In detail the spatial update contains two contraction projectors multiplying a hop difference of norm at most \(2\sin\epsilon\); both this estimate and the thresholds are uniform over all affected slices, since the update is block diagonal in the time coordinate. All undeformed AP hops remain in the free inverse. The relative signed \(p(U)/p(\mathrm{flat})>0\) multiplies all rows of an undivided fixed-field reading. Its square multiplies each same-field determinant and cannot change these signs.

Use the original split-spin projection \(P_\sigma=(I+\sigma\gamma_0)/2\). For \(p_0=(2k+1)\pi/36,\ p_i=2k_i\pi/36\), put \(A=m+\sum_\mu(1-\cos p_\mu)\), \(D=A^2+\sum_\mu\sin^2p_\mu\), \(B_T=\sin^2p_2+\sin^2p_3\), and \(Q=|1+e^{ip_1}|^2\).
The neutral ordered two-sided rows with sink \(X\), source \(Y\), and **without** the common spatial \(36^{-3}\) are the following:
\[
\begin{aligned}
 EE_\sigma(h)&=\frac{e_h e_0}{8N^4}\sum_p Q\frac{A\cos hp_0-\sigma\sin p_0\sin hp_0}{D},\\
 BB_\sigma(h)&=\frac{b_h b_0}{2N^4}\sum_p QB_T\frac{A\cos hp_0+\sigma\sin p_0\sin hp_0}{D},\\
 EB_\sigma(h)&=-\frac{\sigma e_h b_0}{4N^4}\sum_p QB_T\frac{\cos hp_0}{D},\\
 BE_\sigma(h)&=+\frac{\sigma b_h e_0}{4N^4}\sum_p QB_T\frac{\cos hp_0}{D}.
\end{aligned}
\]
For the spin signs the matrices on the two possible left endpoints, before multiplying by shared \(S=e^{2ip_1}(1+e^{ip_1})\) and the \(1/4\) leaves, are \(E=\gamma_0\gamma_1\) and \(B=2i\gamma_1L_T\), \(L_T=\sum_{j=2,3}\sin p_j\gamma_j\). The right endpoint takes the dagger. Inserting the actual flat inverse symbol \(A-i\sum_\mu\sin p_\mu\gamma_\mu\) gives the real traces above. Note in particular the opposite sign in \(EB\) and \(BE\); neither drops in the original fixed-origin reconstruction. The exact checker tests this independently in a complex four-spin Clifford frame and checks every local leaf over all time slices with sufficient spatial support, plus the action multiplicities.

## Original same-field reconstruction and result

Form \(\tau=\delta_t(EE+EB)\) and \(s=\delta_t(BE+BB-EE-EB)\) in each spin, with the linked center stencil \(\delta_t F=(F(13)-F(11))/2\). Convert these two rows to (sum, difference), and the full center row \(c=EE+EB+BE+BB\) to (difference, sum). Then \(P=\det(\tau,s)\), \(\widehat\delta=\det(c,\tau)\), using the native fixed-origin reconstruction in ../majorana_elimination/check_heavy_ward_reflection.py. Both stencils in each determinant come from one and the same actual gauge field, with all finite-volume AP phases included in exactly the free neutral channel. In particular the electric sink rows \(\tau\) of the two fields actually agree: the two temporal neighbors of the changed link yield the same sine sum at time 11, and the stencils also see the same electric mark at 13 and the same source at 0. The magnetic read flips at 11 and changes the reconstructed sign.

The outward intervals in units of \(10^{-48}\) for \(P\), before the common \(36^{-6}\), are respectively
\[
 [1212507989657050813331070937535718,1212507989657050813331070937535720],\quad
 [-1736536745519800830389998339334774,-1736536745519800830389998339334772].
\]
The corresponding \(\widehat\delta\) intervals are
\[
 [2762233597823721330659592480339480,2762233597823721330659592480339482],\quad
 [6831196235398427206617471523464573,6831196235398427206617471523464575].
\]
With the bilateral normalization, the determinants are \(P\simeq+5.57018480720091\times10^{-25}\) and \(-7.97753967771907\times10^{-25}\), both matching determinants positive (\(1.26895259674862\times10^{-24}\) and \(3.13820822708037\times10^{-24}\)). These values are the divided readings; the original common oriented Pfaffian factors can remain attached without affecting any sign. The checker executes 15,552 exact gauge-word geometry checks, 2,744 exact independent complex spin traces, and the directed AP Fourier intervals. This is a fixed-field pair without ambient Haar averaging, even if one replicates each field in both slots of the two-history determinant. It gives a sharp obstruction to using Wilson action, or Wilson action plus the electric centered row, to choose the sign fieldwise. It does not determine an all-origin temporal average or the unrestricted ensemble sign, or change any accepted score.


## Same construction with all 36 temporal origins averaged before the determinant

A distinct equal-action pair strengthens the spatially and temporally translation-averaged obstruction. At the same ordered times use
\[
 U^{(+)}_{\rm all}=(-1,1,-1,0,0,-1,1,-1),\qquad
 U^{(-)}_{\rm all}=(-1,1,-1,-1,1,-1,0,0).
\]
The action multiplicities are now 28 angle-\(\epsilon\) plaquettes and four angle-\(2\epsilon\) plaquettes on each field. For any source time \(o\), express the sink relative to \(o\) in the AP lifted coordinate, including the original fermion rephasing when a slot wraps. The neutral inverse in that lifted basis is \(G(h)\) on all origins, with precisely the same two-sided AP momentum sum; gauge leaves remain periodic. Consequently replace the four ordered shape products \(e_he_0,e_hb_0,b_he_0,b_hb_0\) by their exact correlations \(N^{-1}\sum_o e_{h+o}e_o,\ N^{-1}\sum_o e_{h+o}b_o,\ldots\) **before** reconstructing each ordered Ward row and taking the determinant. This is not a time average of individual determinants.

The upper/lower bounds at fixed absolute scale \(10^{48}\), still before \(36^{-6}\), are \(P>0\) in \([295766520725960458284893502251,295766520725960458284893502253]\) and \(P<0\) in \([-1594587990126627842711415303903,-1594587990126627842711415303901]\). Both matching determinants are positive, respectively \([1573923788917332610171488474686,1573923788917332610171488474688]\) and \([373049450637874803463214166917,373049450637874803463214166919]\) in the same units. After the common spatial normalization, \(P\simeq+1.35873263869576\times10^{-28}\) and \(-7.32543609783605\times10^{-28}\), both matching determinants again positive (\(7.23050606800465\times10^{-28}\), \(1.71376551742597\times10^{-28}\)). Both center \(c_2\) readings agree in this second pair; no claim of equal \(\tau\) for the averaged pair is made. The extended checker executes 31,104 literal gauge-word checks across the four fields. Sign contrast therefore persists also under original same-field full translation averaging; Haar completion over all links remains unproved.
