# N36 equal-action reflection orbits: exact cross-sea weight and matched Haar tubes

Use the specific two full time-origin-averaged reflection profiles \(A,B\) of WARD_N36_EQUAL_PF_REFLECTION_ORBITS.md. Work at \(m=-1/2\), \(\beta=4\log36\), retaining the signed adjoint Majorana sea. This is a finite-cutoff restricted calculation. Neither a selected center nor a matched tube has a claimed non-negligible fraction of the unrestricted signed integral.

## Complete oriented sea, not the neutral valence inverse

On the single varying direction-one spatial bond at each time, the adjoint charge basis splits the sea into the neutral sector (which is exactly free) and conjugate charged sectors with link phases \(e^{\pm2i\epsilon u_t}\). After the transverse momentum sum, the free AP propagator between the two endpoints has only the Clifford matrices \(I,\gamma_0,\gamma_1\). Their algebra on four spins is the direct sum of two identical complex two-spin copies, so compute a single charged determinant in the reduced frame \(\gamma_1=\sigma_3,\gamma_0=\sigma_1\).

In the chosen copy each active time contributes two rank-one perturbations: forward from the right endpoint to the left with spin \(-\) and coefficient \(1-e^{2i\epsilon u_t}\), backward to the right with spin \(+\) and coefficient \(1-e^{-2i\epsilon u_t}\). Select those outputs and corresponding inputs. The exact update determinant is therefore the \(2|\{t:u_t\ne0\}|\)-dimensional determinant \(D_u=\det(I+VG_0U)\), with the phases inserted as in the code. For same-spin selected indices the propagated matrix entry is \(A_1(t-t')-C_1(t-t')\) where \(A_1\) is the coefficient of \(I\) for spatial displacement one and \(C_1\) the coefficient of \(\gamma_1\) at positive displacement; opposite spins use the temporal coefficient \(B_0(t-t')\) at spatial displacement zero. These are finite \(36^4\) AP sums. Explicit weights from the inverse symbol are respectively \((m+W)\cos p_1\cos((t-t')p_0)\), \(\sin^2 p_1\cos((t-t')p_0)\) and \(\sin p_0\sin((t-t')p_0)\), each divided by the full free squared denominator. Time arguments are reduced with the original antiperiodic sign. There is no open-valence approximation.

The two charged copies and their conjugates give the full determinant ratio \(|D_u|^4\). The original signed Pfaffian ratio is \(|D_u|^2\), because the path to flat has positive sheet and \(\|D_\mathrm{flat}^{-1}\|\,\|\Delta D\|\le4\sin\epsilon<1\): the single-bond perturbations are block diagonal in time, and at each time act in two disjoint directional spin-endpoint spaces. The determinant lemma computes the full charged sea, not only modes propagating in the Ward read. The exact interval elimination in the companion script yields
\[
 \frac{\mathrm{Pf}_A}{\mathrm{Pf}_{\rm flat}}
    =0.930620873983931373508057\ldots,\quad
 \frac{\mathrm{Pf}_B}{\mathrm{Pf}_{\rm flat}}
    =0.930285070054564486596568\ldots,\quad
 R_0=\frac{\mathrm{Pf}_B}{\mathrm{Pf}_A}
    =0.999639161404225406304277\ldots .
\]
For the ratio, the certified endpoints at scale \(10^{-48}\) are
\([999639161404225406304276972502925867019481752866,\,
999639161404225406304276972502925867019481777907]\).
Reflection preserves the full signed sea on each orbit as in the preceding packet.

Because the exact Wilson actions match, in the four-atom comparison with equal Haar-cell volumes the normalized B weight is \(R_0/(1+R_0)\simeq0.4999097741\). Average the full native \(\tau,s,c\) rows with these weights **before either determinant**; the script computes both from their outward rational intervals. The exact outward brackets after bilateral normalization are
\[
 P\in[3236589816076460802595,3236589816076460802596]10^{-48},\quad
 \widehat\delta\in[2623613696614200326517,2623613696614200326518]10^{-48}.
\]
Thus the matched mixture of these two equal-action orbits is positively rather than negatively oriented in \(P\), despite the A-orbit negative numerator. This does not contradict the separate negative local orbit; combining determinants directly is invalid. It also says nothing about which neighborhoods dominate.

## Volume-independent relative tube-density estimate

Here \(M\) is the number of nonmatching link locations in the two static centers (at most \(36\)); \(r\) is a common fundamental link angle radius. Map a product Haar tube by \(U_\ell^A=A_\ell V_\ell\mapsto U_\ell^B=B_\ell V_\ell\) with each \(V_\ell=\exp X_\ell,\ |X_\ell|\le r\). This bijection is exactly Haar-volume preserving; it does not restrict the fluctuations to Cartan. For \(r\le1/400\), along the radial paths \(V_\ell(s)=\exp(sX_\ell)\) both native operators have singular value at least \(g=1/4\). Indeed the centered gap is at least \(1/2-2\sin\epsilon>0.3\), and all additional hopping directions together change operator norm by at most \(16r\); this uses adjoint derivatives of norm at most \(2r\) and eight signed shifts. All Pfaffians are on the positive sheet in both tubes. The two operators differ only through the \(M\) nonmatching links. Each such difference uses two hops of rank at most six and rotation difference norm at most \(2\sin(2\epsilon)\), so
\[
 \|D_B-D_A\|_1\le24M\sin(2\epsilon),\qquad
 \|\dot D_B-\dot D_A\|_1\le48Mr\sin(2\epsilon),\quad
 \|\dot D_A\|\le16r .
\]
The resolvent identity applied to the exact derivative of the oriented logarithm gives
\[
 \left|\log\frac{\mathrm{Pf}(U^B)}{\mathrm{Pf}(U^A)}-\log R_0\right|
 \le 12Mr\sin(2\epsilon)\left(16g^{-2}+2g^{-1}\right).
\]
In particular the trace bound pays for the rank of the relative perturbation, not the full spatial volume. For the Wilson energy the derivative of the energy difference vanishes except on at most \(6M\) touching plaquettes, and each difference derivative is bounded by \(8r\). Thus the actual Wilson–Pfaffian density ratio on each coupled tube point is between \(R_0\exp(\pm LMr)\), where \(L=48\beta+12\sin(2\epsilon)(16g^{-2}+2g^{-1})\). The same holds for total tube weights with the original common vacuum normalization, irrespective of the complement. Reflection can be applied to both tubes to make equal-volume reflection-invariant unions; for sufficiently small radii all four center neighborhoods are disjoint. As \(r\downarrow0\), normalized raw rows of the paired two-orbit union converge to the exact weighted atom comparison above by continuity and this relative density control. The strict \(P,\widehat\delta>0\) therefore persist on actual sufficiently small matched product-Haar tube integrals (and the negative A-orbit persists on its own two tubes). No lower bound on absolute relative tube mass or sign of unrestricted ensemble is proven.
