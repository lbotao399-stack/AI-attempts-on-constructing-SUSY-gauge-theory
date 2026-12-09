# D05: localized protected charge and the original rectangular spectrum

Use the original AP adjoint half-overlap \(D(U)\), collar, running \(\beta=3\log N/\pi^2\) and minimal \(+4\) sector. Let \(E\) embed its four complex zero modes, \(P=EE^\dagger\), and \(\rho(A)=\operatorname{Tr}(E^\dagger 1_AE)/4\). The local spectrum below is that of the **same** \(D(U)\) with restricted input columns and all original output rows. There is neither a new boundary operator nor a change in the thermal seam.

## Concentration gives a leakage-gained four-plane

Suppose \(\rho(B_R)\ge1-\varepsilon\) for \(1\ll R<N/8\) in fine-site units. For a scalar Lipschitz cutoff \(\chi=1\) on \(B_{5R/4}\) and zero outside \(B_{2R}\), exponential row and column locality of the actual cutoff overlap gives
\[
 \|[D,\chi]\|\le C/R,\qquad
 \|[D,\chi]1_{B_R}\|\le Ce^{-cR}.
\]
The first uses \(|\chi(x)-\chi(y)|\le C d(x,y)/R\) under the weighted Schur sum. The second uses the \(R/4\) buffer, so every nonzero commutator kernel entry on those columns crosses a distance at least \(R/4\). Also \(\|1_{B_R^c}E\|\le2\sqrt{\varepsilon}\) by the rank-four trace. Thus
\[
 \|D\chi E\|\le C\sqrt{\varepsilon}/R+Ce^{-cR},\qquad
 E^\dagger\chi^2E\ge(1-4\varepsilon)I_4.
\]
For \(\varepsilon<1/8\), min-max on the actual four-dimensional supported input \(\chi E\) shows
\[
 s_4^\uparrow(D|_{\ell^2(B_{2R})})\le C\sqrt{\varepsilon}/R+Ce^{-cR}.
\]
This is \(o(1/N)\) for shrinking deficit at fixed physical \(R/N>0\), not merely a typical \(O(1/N)\) low-mode event.

## Converse on a true fifth-gap stratum

If the first nonzero global singular value satisfies \(s_5^\uparrow(D)\ge g>0\), any local four-plane \(L\) with \(\|D|_L\|\le\lambda<g\) obeys
\(\|(1-P)|_L\|\le\lambda/g\). Summing over an orthonormal basis of \(L\) supported in \(A\) gives
\[
 4\rho(A)=\operatorname{Tr}(P1_A)\ \ge\ 
 \operatorname{Tr}(P P_L)\ \ge\ 4(1-\lambda^2/g^2).
\]
If two genuinely disjoint input regions have such four-planes, they are orthogonal. Their projected traces add to at most \(4\), hence \(\lambda_1^2+\lambda_2^2\ge g^2\). This also follows with different bound parameters or radii. In particular two disjoint rectangular regions cannot each host a candidate with \(\lambda<g/\sqrt2\).

## Interface with the finite original source test

For the [finite shifted cell certificate](d05_native_fixed_disjoint_participation_1842.md), choose a pointwise average gap budget \(\varepsilon_0\). Some shift has \(e_s\le\varepsilon_0\); if \(B_U\le\eta/J\), its clipped term is at most \(\eta\), and a cell has \(r_{si}\ge1-2\varepsilon_0-\eta\). The kernel density of its enclosing ball is no smaller. A fixed list of enclosing balls and the forward estimate therefore cover the small-\(B_U\) event by a finite union of rectangular low-mode events at threshold \(C\sqrt{2\varepsilon_0+\eta}/R+Ce^{-cR}\). On the fifth-gap stratum the converse distinguishes genuine localized protected quartets from other local modes. The finite covering avoids a cutoff-dependent union over fine sites.

For clarity on normalization, on any chosen genuine source event \(\mathcal G\) one may estimate the separated contribution below by \((2\eta/J)\int_{\mathcal G\setminus\cup_i\mathcal E_i}p_{\rm red}d\mu_\beta/c_1\), where \(\mathcal E_i\) are those fixed rectangular events, using the shift-averaged separated list and the normalized pair convention. Neither a vacuum-only rarity estimate nor a bulk spectral count bounds this original charged source ratio. The protected modes themselves create the bad local quartet, so ordinary compensation of one quartet cannot provide the missing rare-event estimate. No gate or score change.
