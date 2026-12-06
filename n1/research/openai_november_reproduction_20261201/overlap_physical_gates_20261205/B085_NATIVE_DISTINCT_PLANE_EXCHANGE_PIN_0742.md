# Native distinct-plane bivectors: exchange filter and true pinned source

In the exact two-curvature layer with the original \(Q_+\), admitted scalar comparison \(A\), \(F=f(A)\), \(R_t=(A+t)^{-1}\), and original Stieltjes measure, take distinct planes \(p,q\) sharing one coordinate. This includes any distinct planes whose underlying plaquettes share an actual link. Write unit Hermitian blades \(\Gamma_p=i\gamma_\mu\gamma_\nu\), outer \(C_{2,p}^{\rm ctr}=\Gamma_p H_p\), inner \(C_{2,p}=\Gamma_p B_p\), with the actual Hermitian \(H_p,B_p\) on color/site. These are directional aggregate coefficients, not a projection onto one particular pair of plaquettes unless all active plaquettes meet the same varied link. Set
\[
 C_{pq}=i\Gamma_p\Gamma_q,\qquad Q_{pq}=\tfrac14\operatorname{Tr}_{s}(C_{pq}Q_+),\qquad Q_s=\tfrac14\operatorname{Tr}_{s}Q_+.
\]
The blade is a Hermitian involution and is the bivector of the two non-common directions (with the written orientation), not a pseudoscalar. Since \(Q_+\ge0\), \(Q_{pq}\) is Hermitian and \(-Q_s\preceq Q_{pq}\preceq Q_s\); to see the latter, for a color/site vector take the partial trace of the positive compression of \(Q_+\) against \(I\pm C_{pq}\). The actual intrinsic reader need not vanish or commute with \(A\).

The resolvent expansion and cyclic left placement of \(Q_+\) give the ordered \(p\to q\) term as
\[
 -4i\int\operatorname{Tr}Q_{pq}\{F H_pR_t B_q R_t -R_t B_qR_t H_pF\}\,d\mu(t).
\]
In the second sandwich, the spin order reverses; \(\Gamma_q\Gamma_p=-\Gamma_p\Gamma_q\) gives the crucial minus. Adding \(q\to p\) simultaneously gives the same displayed expression with \(H_pR_tB_q\) replaced by \(Z=H_pR_tB_q-H_qR_t B_p\), and its reversed partner by \(Z^\dagger\). Put \(S=(Z-Z^\dagger)/(2i)\), \(K=(Z+Z^\dagger)/2\), both Hermitian; then the unordered sector is
\[
 4\int\operatorname{Tr}Q_{pq}\{F S R_t+R_t S F-i(F K R_t-R_t K F)\}\,d\mu(t).
\]
This identifies the actual opposite-plane skew color/site exchange; order, AP and literal spin source are not replaced.

Let \(W_t=(F R_t)^{1/2}\), \(G_t=[F(A+t)/(1+t)]^{1/2}\). The preceding expression inside braces can be written exactly
\[
 W_t\bigl[2S+G_t^{-1}[G_t,[G_t,S]]G_t^{-1}
         -iG_t^{-1}[G_t^2,K]G_t^{-1}\bigr]W_t .
\]
The two coherence losses are respectively quadratic and linear in the actual bivector reader, by cyclicity and the same uniform functional resolvent estimates as the equal-plane layer. In estimating the trace-norm defects, \(Q_{pq}\) need not be positive.

On the genuine one-link identity exterior, every activated directional coefficient satisfies \(H_p=\rho(s)B_p\) with the same true four-pivot multiplier \(\rho(s)>0\). Hence \(Z^\dagger=-Z\), \(K=0\) **exactly**, so the entire linear coherence term disappears after directional exchange; neither ordered term is assumed zero. The main is the difference of two actual ordered local paths measured by \(Q_{pq}\), not a signed or positive square. Each \(B_p=J_e K_p J_e\) with exponential site pin \(J_e\) and \(\|K_p\|\le C r\) for the actual one-link excursion \(r\). Thus both \(S\) and every \(F S R_t,R_t S F\) have two-sided pins: conjugating \(F\) and \(R_t\) by \(J_e\) or its inverse uses the true gapped finite-range \(A\), uniform on admissible charts, giving
\[
 \|J_e^{-1}(F S R_t+R_t S F)J_e^{-1}\|
       \le C r^2(\ell+t)^{-2}.
\]
The trace bound \(\|J_eQ_{pq}J_e\|_1\le\operatorname{Tr}(Q_sJ_e^2)\) follows by tracing the positive/negative spectral projections of \(J_eQ_{pq}J_e\) against \(\pm J_eQ_{pq}J_e\preceq J_eQ_sJ_e\). Thus in the original reader the absolute entire unordered contribution is bounded by \(C r^2\operatorname{Tr}(Q_sJ_e^2)\) after actual Stieltjes integration. This uses the same original source and normalizer, and integrates only as a pointwise supplier. It neither estimates the original distribution of the source pin nor asserts that the term has a fixed sign or is globally negligible.

Replay: 1,836 exact finite-field ordered Clifford signs, trace cyclic reduction, exchange/decomposition fixtures. No integrated Ward gate or score claimed.


## Read the site pin on the original projected current

With the native \(\Omega=\Pi_g F_{\mathrm{src}}\Pi_g\) and \(Q=(1-D^\dagger)\Omega(1-D)\), the spin-scalar pin commutes with chirality. Its original local scalar source mass is exactly
\[
 4\operatorname{Tr}(J_e^2 Q_s)=\operatorname{Tr}(J_e^2 Q)
 =\|J_e(1-D^\dagger)\Pi_g F_{\mathrm{src}}^{1/2}\|_2^2 .
\]
The admission-gap Wilson contour gives uniform exponential locality of the actual \(D\) including its AP phases. Choose the exponent of \(J_e\) smaller than this decay rate. The Schur bound on \(J_e(1-D^\dagger)J_e^{-1}\) implies that the displayed quantity is at most
\[
 C\|J_e\Pi_g F_{\mathrm{src}}^{1/2}\|_2^2
   =C\operatorname{Tr}(\Omega J_e^2).
\]
For an actual normalized current profile \(F_{\mathrm{src}}=|f\rangle\langle f|/\|f\|^2\) this is \(C\|J_e\Pi_g f\|^2/\|f\|^2\). It does not require \(\Pi_g\) to be local, commute with the pin, or be replaced by a bare spectral projection. Both sides for the physical ensemble are integrated on the same \(Ww/Z_A\) only. A bare local row norm is not a bound on the actual projected density and the ambient average still needs proof.
