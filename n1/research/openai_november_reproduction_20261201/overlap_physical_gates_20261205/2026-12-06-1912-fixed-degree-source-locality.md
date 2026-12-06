# Actual fixed-degree Legendre locality on a fixed native flat-exterior patch

Keep the literal complete positive-exponent Majorana source functional at fixed ternary width \(b\) (including \(b=1\)), as in [#410](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/410), with a local transported coarse frame. Hold the exterior flat AP identity and vary a fixed finite patch of links \(S\) in the original cap, collar and Wilson Haar law. Use the conditional positive body \(Z=\int\operatorname{Pf}(CD_U)d\nu>0\), with the same flat-relative lower bound by a neighborhood of identity. No singular history is discarded. This note proves actual quartic coefficient anchoring, not only the locality of the quadratic inverse in the preceding checkpoint.

Write \(A_U=C_f D_U\), \(A_0=C_f D_0\), \(\Delta A=A_U-A_0\), \(M_U=b^{-1/2}Q_U\), using the fine/coarse charge matrices \(C_f,C_c\). The literal source exponent has \(\frac12\psi^TA_U\psi+\eta^TM_U\psi\) plus the original prescribed coarse contact term, independent of \(U\) in this frame. Let \(F_0=G_0^{-1}\) be the free coarse inverse. Set \(\eta=C_c F_0 \xi\). Make the exact Berezin translation
\[
\psi=\chi+v,\qquad v=A_0^{-1}M_0^T\eta.
\]
It removes the free cross term, since \(v^TA_0=-\eta^TM_0\). It yields the free coarse Gaussian factor (including the retained contact) times the original \(A_U\) density in \(\chi\) with extra source terms
\[
 v^T\Delta A\,\chi+\eta^T(M_U-M_0)\chi,\qquad
 \tfrac12 v^T\Delta A\,v+\eta^T(M_U-M_0)v .
\]
These signs follow by Grassmann anticommutation, not by a commuting square completion. In particular a second independent Gaussian approximation of the interacting measure is not made.

By the charge compatibility of the real block coisometry, \(v=b^{-1/2}D_0^{-1}Q_0^\dagger F_0\xi\). For \(b>1\) the free leg identity from the preceding quadratic result makes this \(b^{-1/2}c_b^{-1}(D_0+\tau P_0)^{-1}Q_0^\dagger\xi\), which is exponentially local in the fixed width. For \(b=1\), \(F_0=D_0\) and \(v=\xi\) in the same frame. Both \(\eta\) and \(v\) are therefore exponentially local in \(\xi\). The actual \(\Delta A\) is exponentially bilateral about the finite patch, and \(M_U-M_0\) is supported within its fixed local block neighborhood. It follows that each external coefficient of the added linear-in-\(\chi\) term is a covector of the form \(W u_a\) with \(\|u_a\|\le C e^{-c d(a,S)}\), after weakening the exponential if necessary, where \(W\) is a scalar fine patch weight. The constant quadratic source term likewise has bound \(C e^{-c[d(a,S)+d(a',S)]}\). All of this is deterministic for the true patch only.

For any fixed number \(2r\) of such fine \(\chi\) covectors, the undivided raw Pfaffian cofactor integral is bounded by \(C_{S,r}p_0\) times their normalized norms. Indeed group the \(2r\) legs arbitrarily into \(r\) skew rank-two matrices; the coefficient of the product of \(r\) variables in the *oriented* source polynomial gives their Berezin wedge up to constant sign. On the unit polydisk, free-relative trace norm is bounded uniformly: each localized test leg costs a bounded \(\|S_0W\|\), each rank-two change has bounded nuclear norm, and the genuine finite-link kernel difference has bounded relative trace norm. The determinant bound and Cauchy control the coefficient even when the interacting scalar body is zero. This includes the actual four-leg saturated terms; a singular history is never replaced by a Gaussian with invented inverse.

Divide the fully integrated polynomial by \(Z\), factor its exact free Gaussian and take the nilpotent logarithm **after** integration. At each fixed even degree, the remaining coefficients in the free-amputated \(\xi\) coordinates are bounded by \(C_{b,S,r}(2+\beta)^{C_{b,S,r}}\prod_a e^{-c d(a,S)}\): in finite degree all terms just partition the finite external index list, and the preceding Cauchy bounds multiply; \(\int d\nu/Z\) costs the flat-relative polynomial in \(\beta\). In particular degree four of the exact connected source logarithm has this bound in \(\xi\).

For the actual quartic Legendre term \(\Gamma_{b,4}(\varphi)\), evaluate the connected quartic at the actual quadratic relation \(\eta=C_c F_b\varphi\). The cubic correction to the odd inverse does not contribute at degree four because the quadratic Legendre expression is stationary at its linear inverse. Equivalently feed \(\xi=G_0 F_b\varphi\) into the already bounded quartic. The preceding result \(F_b-F_0=\widetilde W M\widetilde W\) implies \(G_0F_b=I+G_0\widetilde W M\widetilde W\); \(\|G_0\widetilde W\|\) is uniformly bounded by the free AP column estimate and the finite block width. For each anchored covector of the quartic, contraction with this last factor is bounded by its \(\ell^2\) norm times \(\|G_0\widetilde W\|\|M\|\widetilde W(a)\); apply in each leg. Therefore every actual quartic coefficient obeys
\[
 |\Gamma_{b,4}(a_1,a_2,a_3,a_4)|\le
 C_{b,S}(2+\beta)^{C_{b,S}}
 \exp[-c_b'\textstyle\sum_{\ell=1}^4 d(a_\ell,S)] .
\]
There is no quartic term in the free reference. This gives localization away from the patched link union; it does not give decay controlled by mutual distances inside an expanding patch. All analytic weights and constants depend on the fixed block width and finite patch; both the actual singular-sector four-source terms and all contact terms were retained. This does not establish growing-width or ambient Legendre locality, a local renormalized mass, control of all degrees in one norm, or any new score.

## Every fixed higher degree: a weighted tree bound

Fix a finite maximum degree and let \(B_0=C_c F_0\), \(B=C_c F_b\); both are skew and invertible in the original conventions. In the free-amputated coordinates write \(L(\xi)=W_{\ge4}(B_0\xi)\) for the already bounded connected polynomial with the quadratic part omitted. The full odd inverse obeys the exact formal equation
\[
\xi=B_0^{-1}B\,\varphi-T\,\partial_\xi^L L(\xi),
\qquad T=B_0^{-1}B B_0^{-T} .
\]
This follows by the linear change of variables in the left gradient: \(\varphi=G_b C_c^{-1}\eta+B_0^{-T}\partial_\xi^L L\). The inverse is obtained recursively by adding known homogeneous degrees, because the nonlinear term starts in degree three.

Choose one coarse weight \(\Omega(a)=e^{-a_0d(a,S)}\) with exponent small enough that the finitely many chosen \(L\)-coefficients have one \(\Omega^2\) factor per leg, and the quadratic anchoring still has at least this decay. Uniform free column bounds and \(B_0^{-1}B=G_0F_b\), \(B_0^{-T}=-G_0 C_c^{-1}\) show \(\|\Omega T\Omega\|\le C\). An internal line between two anchored tensors is then absolutely bounded by
\[
\sum_{ij}\Omega_i^2|T_{ij}|\Omega_j^2
\le \|\Omega T\Omega\|\left(\sum_i\Omega_i\right)^2,
\]
and the sums are independent of ambient volume for a fixed patch. The linear input \(G_0F_b\) preserves exponential anchoring of each exterior leg by the previous \(\ell^2\) argument. The output of the inverse source map \(\eta=B_0\xi\) has nonlinear term \(-B B_0^{-T}\partial_\xi^L L\); the operator \(B B_0^{-T}=-C_c F_bG_0 C_c^{-1}\) preserves anchoring on the opposite side, since \(F_bG_0=I+(F_b-F_0)G_0\) and \(F_b-F_0\) is bilateral. Thus each fixed-degree recursion uses a finite sum of products of anchored coefficients with bounded internal contractions, and the same type of exponential bound holds for the external indices of its nonlinear inverse source term. Finally \(\partial_\varphi^L\Gamma=\eta\) for the literal Legendre convention, so the coefficients of \(\Gamma\) of every chosen degree \(\ge4\) inherit the bound. Grassmann signs in these contractions do not affect the absolute estimate. Constants can grow with the fixed degree; no summable all-orders source norm or nonzero uniform source radius is inferred.

An independent audit checked the free Berezin shift signs, onsite charge conversion, that all four residual terms are retained, and the quartic stationarity step. The coefficient bound is on the oriented raw Pfaffian polynomial, not a holomorphic use of its absolute value.
