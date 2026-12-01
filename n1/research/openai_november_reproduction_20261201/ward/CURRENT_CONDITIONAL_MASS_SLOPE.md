# Current-conditioned scalar response: multiplicative bound and sign obstruction

Keep the original AP transfer, signed physical \(Z=\operatorname{Tr}X^N\), mass, compact-band marks and unmarked slots of the preceding estimate. The physical weighted Schatten estimate applies to the complete relative electric mark on a fixed compact band of transfer-energy differences; high energy differences and a physical Ward slope are not controlled.

## Actual marked-state estimate without additive vacuum tail

Let \(V_s=N^3\), \(H\) be the original uniform scalar insertion in one slot, \(h_0=\operatorname{Tr}(X^NH)/Z\), and \(\omega(Y)=\operatorname{Tr}(X^NY)/Z\). The original pressure comparison and the estimate on the true mean give
\[
 \omega(e^{u(H-h_0)})\le e^{C V_s(u^2+\epsilon_N)},\qquad |u|\le u_*,
 \qquad \epsilon_N=\beta^{-1/6}.
\]
Here the change from the finite free mean costs at most \(C V_s|u|\sqrt{\epsilon_N}\), absorbed into the stated bound. \(u_*>0\) is fixed inside the cap for all large \(N\). Any alternative proved pressure error can replace \(\epsilon_N\).

At an unmarked slot balance powers across the complete compact-band marks, as in the preceding estimate. In the balanced trace put \(G_i=X^aY_iX^{b/2}\), \(2a+b=N\), including the appropriate actual modular factor in \(Y_i\). Set
\[
 g_i=Z^{-1}\|G_i\|_2^2,\qquad M_i=\|X^{-b/2}Y_iX^{b/2}\|^2/g_i .
\]
The conjugation is the bounded Fourier multiplier afforded by the smooth compact mark, not an inverse applied to an unfiltered vector. At \(g_i=0\) the corresponding mixed term is zero. Otherwise \(M_i\ge1\), and
\[
 \rho_i=G_iG_i^\dagger/(Zg_i)\preceq M_i X^N/Z .
\]
Indeed \(G_i=X^{N/2}(X^{-b/2}Y_iX^{b/2})\). For a sum of readers replace the numerator of \(M_i\) by the sum of squared operator norms; add the positive \(G_iG_i^\dagger\) terms in the state. The original short and long arcs have separate orientations. No commutation between \(H,X,Y_i\) is assumed.

For \(t>0\), use \(e^{t|H-h_0|}\preceq e^{t(H-h_0)}+e^{-t(H-h_0)}\), operator domination, and scalar Jensen for the spectral measure of \(H\) in the **actual current state**. Then
\[
 \operatorname{Tr}(\rho_i|H-h_0|)
 \le CtV_s + [C V_s\epsilon_N+\log(2M_i)]/t .
\]
Optimize with \(t\le u_*\), using also the deterministic cap \(0\preceq H\preceq C V_s\), to obtain
\[
 V_s^{-1}\operatorname{Tr}(\rho_i|H-h_0|)
 \le C\min\{1,\sqrt{\epsilon_N+V_s^{-1}\log(2M_i)}\}=C\kappa_i.
\]
In particular the **mixed** insertion is bounded entirely multiplicatively:
\[
 Z^{-1}\left|\operatorname{Tr}[(H-h_0)G_A G_B^\dagger]\right|
 \le C V_s\sqrt{g_Ag_B\kappa_A\kappa_B}.
\]
This is Hilbert--Schmidt Cauchy--Schwarz after factoring with \(|H-h_0|^{1/2}\) and its sign. If the operator bounds are polynomial and \(g_i\ge e^{-O(V_s\epsilon_N)}\), this gives the previous \(\beta^{-1/12}\) loss with no additive tail to divide. A common centered shift is included by its \(\sinh\xi\) factor in the relevant \(Y_i\); its modular norm and reflected norm can separately be majorized by \(C_L/N\) times the unshifted bounds to use the unshifted \(M_i\). The coefficient \(V_s\) is still present for each slot. A bounded operator modular norm is not available for the full electric mark, but the following thermal trace argument dispenses with it.

## Complete electric marks via original-state weighted Schatten norms

Put \(\rho_0=X^N/Z\) and write \(G_i=X^{N/2}C_i\), with \(C_i=X^{-b/2}Y_iX^{b/2}\) interpreted as the same smooth modular frequency multiplier. For any bounded positive \(F\), factor the **original** trace as
\[
 g_i\,\operatorname{Tr}(\rho_i F)
 =\operatorname{Tr}[(\rho_0^{1/4}F\rho_0^{1/4})
                   (\rho_0^{1/4}C_i C_i^\dagger\rho_0^{1/4})]
 \le \sqrt{\omega(F^2)}\,\|\rho_0^{1/4}C_i\|_4^2 .
\]
Indeed the first factor's Hilbert--Schmidt norm is bounded by \(\sqrt{\omega(F^2)}\) since \(\sqrt{p_a p_b}\le(p_a+p_b)/2\) in the eigenbasis of \(\rho_0\); the second factor's norm is precisely the square of that weighted Schatten-4 norm. In particular \(M_i^{(4)}=\|\rho_0^{1/4}C_i\|_4^2/g_i\ge1\). Taking \(F=e^{t|H-h_0|}\), \(0<2t\le u_*\), and then using the already proved pressure estimate at \(\pm 2t\), gives the same \(\kappa_i\) and mixed estimate with \(M_i^{(4)}\) in place of \(M_i\). The bounded \(H\) at each finite \(N\) permits this positive test. This method can retain the smaller of the resulting bounds when both are available.

To estimate \(M_i^{(4)}\) without dropping the electric term, note that the modular Fourier representation \(C_i=\int\widehat f_i(s)X^{is}B_iX^{-is}\,ds\) has bounded \(L^1\) multiplier norm on the fixed compact band. Since \(X^{is}\) commutes with \(\rho_0\), Minkowski and unitary invariance imply \(\|\rho_0^{1/4}C_i\|_4\le C_L\|\rho_0^{1/4}B_i\|_4\). Apply it termwise to the various complete grouped marks with their own constant half-shifts, whose extra relative exponential is part of \(f_i\). For the spatially summed electric derivative the exact CAR estimate gives \(B_i B_i^\dagger\preceq C(1+\mathcal C)\), where \(\mathcal C=V_s^{-1}\sum_e C_e\) is the native total electric Casimir per volume. A positive operator order implies order of Hilbert--Schmidt norms. Therefore
\[
 \|\rho_0^{1/4}B_i\|_4^2
 \le C\|\rho_0^{1/4}(1+\mathcal C)\rho_0^{1/4}\|_2
 \le C\sqrt{\omega((1+\mathcal C)^2)}.
\]
The last quantity is polynomial at the original negative mass by the existing local Casimir estimate and convex averaging of the commuting \(C_e\). For bounded grouped force and magnetic terms the weighted norm is bounded by their usual operator norm. All these are **estimates at the same \(Z\)**, not replacement by a positive reference. To justify unbounded forms, compress each raw mark by finite transfer spectral projections. These commute with \(\rho_0\) and \(X^{is}\); the corresponding weighted Schatten operators converge in the ideal norm because the right-hand side above is finite. The modular transform then converges in the same norm, giving the exact original filtered entries. The resulting positive and mixed traces are therefore defined by this limit, without discarding any electric charge sector.

Consequently the full fixed compact-band estimate is multiplicative with a polynomial numerator inside \(M_i^{(4)}\). This is sharper than adding a superpolynomial additive error to a possibly vanishing physical current norm. To recover the specific \(\beta^{-1/12}\) rate the actual \(g_i\) still needs to satisfy \(\log(1/g_i)=O(V_s\epsilon_N)\). No such lower is proved here on a genuine tuned trajectory; the deterministic cap only gives the weaker \(\kappa_i\le1\) in its absence. No high-band estimate, projected sign, or score follows.

The same argument gives a full fixed-order moment version in each actual current state. Markov and optimization in the exponential bound give, for \(0\le x\le C_0\) on the deterministic support,
\[
 \rho_i\big(|H-h_0|>V_sx\big)
 \le \min\{1,\,2 M_i^{(4)} e^{C V_s\epsilon_N-c V_s x^2}\}.
\]
Choose the small coefficient of the optimizing \(t\sim x\) so that \(2t\le u_*\) on that support. Integrating this tail in \(x\) (with \(\log 2/V_s\) absorbing the microscopic Gaussian width) gives, for each fixed \(p>0\),
\[
 \operatorname{Tr}(\rho_i |H-h_0|^p)
 \le C_p V_s^p\min\{1,(\epsilon_N+V_s^{-1}\log(2M_i^{(4)}))^{p/2}\}.
\]
In particular the preceding exact same-slot variance with its canonical contact is bounded in this centered scale at any balanced unmarked slot. This inequality alone does not identify the mixed sign or estimate products of mass insertions at distinct spacetime slots.

A separate exact support reduction: if two marks have \(|\log(\lambda_i/\lambda_j)|\le2L/N\), only \(|\log(\lambda_i/\lambda_j)|\le4L/N\) matrix entries of \(H\) contribute to their closed three-insertion trace. The three frequencies telescope around its spectral triangle, on either arc. This does not constrain the individual many-body energies.

## Why scalar pressure and unsigned current norm cannot sign the slope

This is an abstract finite positive AP transfer fixture, **not** an assertion about the gauge-integrated Wilson model. It preserves an exact hole-number mass deformation, parity, both original arc terms, compact energy differences, and the determinant algebra of the Ward readout. Fix \(N\) divisible by 6, \(t=N/3\), and \(q_j=1-j/N\), \(j=1,2\). Index eigenstates by \((j,\sigma,n)\), \(\sigma=\pm\), with \(n=0,1\) of parity \(n\). Choose \(k_\pm=k_0\pm k\), \(1\le k_\pm<C V_s\), \(k\asymp V_s\sqrt{\epsilon_N}\), as integers, and set
\[
 X_m(j,\sigma,n)=q_j^n(1+m)^{k_\sigma-n}.
\]
This is the uniform relative hole-number deformation for \(b=1\) at the base, on a restricted spectator-occupation Hilbert space (take even spectator occupancy). The base \(H\) has values \(k_\sigma-n\). Since all values lie within \(k+1\) of \(k_0\), its centered scalar log moment bound follows by completing the square, with the same constant in both tests below.

A Hermitian odd mark flips \(n\) in a designated \(j,\sigma\) pair. At \(m=0\) these marks have frequencies \(O(N^{-1})\) and constant operator norms. Their two-point readings keep both AP arcs:
\[
 c_{j,\sigma}(m)=\frac{(1+m)^{N k_\sigma}}{Z_m}
 \left[(q_j/(1+m))^t+(q_j/(1+m))^{N-t}\right].
\]
Put \(c_j=c_{j,+}+c_{j,-}\), and let \(d_{j,\sigma}\) be the exact centered time difference of that reading, \(d_j=d_{j,+}+d_{j,-}\). The two tests have mixed rows \(\tau^{(\sigma)}=(2d_{1,\sigma},d_2)\). Produce these by a second odd mark with coefficient 2 in the indicated flavor and 0 in the other for \(j=1\), and coefficient 1 in both flavors for \(j=2\). At \(m=0\), flavor degeneracy makes all vacuum data, diagonal reflected norms, and mixed readings identical between the tests. Both satisfy \(\tau=d\). The Wronskian \(W=\det(c,d)\) is nonzero: \(d_j/c_j=-\sinh(a_j)\tanh((N-2t)a_j/2)\), \(a_j=-\log q_j\), is strictly decreasing in \(a_j>0\). Reorder both components if a positive convention for \(W\) is needed.

Thus \(P^{(\sigma)}=\det(\tau^{(\sigma)},d)=0\) at the same base, not merely small. In the derivative of \(d_{1,+}-d_{1,-}\) the common derivative of the clock and \(Z_m\) cancel exactly; only the scalar weights differ. This gives
\[
 \left.\frac{d}{dm}\frac{2P^{(\pm)}}{W}\right|_{m=0}
 =\pm\frac{2Nk\,d_1d_2}{W}.
\]
The magnitudes are \(\Theta(k)\) since \(d_j=\Theta(N^{-1})\), \(W=\Theta(N^{-1})\) and \(c_j=\Theta(1)\). Their signs are opposite although the listed unsigned inputs and readouts agree at the base. In the fixture \(H\) is even exactly transfer-diagonal, so removing nonresonant \(H\) cannot cure this abstract ambiguity. The fixture does not replace the original gauge-integrated scalar contact or certify a Wilson counterexample. It identifies the missing information as the signed alignment of critical current channels with the scalar density, beyond both unmarked concentration and an unsigned reflected current floor. No score change.
