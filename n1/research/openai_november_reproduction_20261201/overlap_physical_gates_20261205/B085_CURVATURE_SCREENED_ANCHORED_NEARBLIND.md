# Native overlap curvature-screened anchored mark and rooted near-blind estimate

Use the actual admitted AP overlap \(D\), \(A=D^\dagger D\), \(S=(D^\dagger-D)/2\), \(S^\dagger S=A(1-A)\), and original positive scalar-site patch anchor \(W=J^2\). Denote by \(p_W\) its raw oriented Pfaffian and integrate only against the original \(d\mu_g/Z_0\) on the same selected shell. There is no substitute Wilson inverse or changed gauge measure. The donor form supplier is [the fixed-regulator covariant form estimate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/83eebcf0e3a099c2c10f2854e30777ecf715c015/n1/research/overlap_adjoint_20261205/plaquette_low_mode_count.md), Eq. (3): \(L\preceq14 A+W_{\rm geo}\), with \(L\) the actual covariant Wilson half-Laplacian including AP phases and \(W_{\rm geo}(x)\) the specified nonnegative adjacent plaquette-chord potential. Here \(W_-\) means the fixed opposite-chiral site-diagonal source anchor (not \(W_{\rm geo}\)).

## Curvature-screened anchored row, uniform through true zero sectors

Set \(U=W_{\rm geo}/14\), \(E_*=1-P_{\ker A}\), \(R_{\tau,*}=E_*(A+\tau^2)^{-1}E_*\), and
\[
 \widehat R_{\tau,*}=E_*[E_*(A+\tau^2+U)E_*|_{E_*}]^{-1}E_* .
\]
The latter is only an algebraic comparator for bounding the source at the same field; no Pfaffian is computed with this replacement. In particular it does not change \(p_W\), either on invertible histories or at exact massless zeros. The extended inverse of the compression satisfies \(\widehat R_{\tau,*}\preceq(A+\tau^2+U)^{-1}\): for \(B=A+\tau^2+U\) the compressed inverse is \(B^{-1/2}\Pi_{\mathrm{ran}(B^{1/2}E_*)}B^{-1/2}\). The native form then gives the further upper bound \(14(L+14\tau^2)^{-1}\). The covariance heat kernel on the genuine torus has diagonal \(\le C[(1+t)^{-2}+V^{-1}]\) by termwise domination of unitary spin-color transports, including AP signs and winding. Thus for the **actual site-diagonal** W row
\[
 \operatorname{Tr}W_- \widehat R_{\tau,*}
 \le C(1+(V\tau^2)^{-1})\operatorname{Tr} W_- .
\]
A bare trace bound for an arbitrary nonlocal anchor is not sufficient for this particular local heat supplier.

The true odd probe before the trivial scalar physical-mass factor is \(Y=S R_{\tau,*}W_-^{1/2}\). Exact resolvent identity on \(E_*\) gives
\[
 Y=S\widehat R_{\tau,*}W_-^{1/2}
   +S\widehat R_{\tau,*}E_*U R_{\tau,*}W_-^{1/2}.
\]
Since \(S^\dagger S\preceq A\), the first square norm is bounded by \(\operatorname{Tr}W_-\widehat R_{\tau,*}\); the operator multiplying \(U^{1/2}R_{\tau,*}W_-^{1/2}\) in the second term has norm at most one (factor \(\widehat R_{\tau,*}^{1/2}\), using both \(S^\dagger S\preceq A\) and \(E_* U E_*\preceq E_* B E_*\)). Hence
\[
 \|Y\|_{\rm HS}^2\le
 C(1+(V\tau^2)^{-1})\operatorname{Tr}W_-
   +2\|U^{1/2}R_{\tau,*}W_-^{1/2}\|_{\rm HS}^2 .
\]
Here no exact-zero pole or surrogate correction was introduced: the inverse is compressed **before** turning on the curvature potential. For \(m=\tau/\sqrt{1+\tau^2}\), the true physical opposite-chiral probe is \(O_m=S R_{\tau,*}/(1-m^2)\). The exact two-mass contrast has \(\mathcal B_m\asymp O_m^\dagger O_m\) at fixed mass ratio, so this bound prices the actual anchored two-probe marker on its unchanged shell. The screened first term is uniform at \(\tau\sim 1/b,\ V\sim b^4\), including channels missed by Q.

A useful sufficient relative criterion is on the *actual curvature return*, not the total plaquette expectation. Fix \(s\le1/\sqrt2\), and put \(Z=R_{\tau,*}1_{\{0<|D|\le s\}}W_-^{1/2}\). The complementary curvature return costs \(C_s\operatorname{Tr}W_-\) because \(R_{\tau,*}\) there has norm \(\le s^{-2}\). If in the original integrated raw shell
\[
 \int_{\mathcal E}p_W\|U^{1/2}Z\|_{\rm HS}^2\,d\mu_g
 \le \epsilon\int_{\mathcal E}p_W\|A^{1/2}Z\|_{\rm HS}^2\,d\mu_g
\]
with sufficiently small fixed \(\epsilon\), this term is absorbed. Indeed on these soft slots \(A\le2S^\dagger S\) and the \(S Z\) contribution is orthogonal to the remaining spectral contribution of \(Y\). Then the actual two-probe pressure stays at most \(C_s(1+(V\tau^2)^{-1})\operatorname{Tr}W_-\,P_0\), with \(P_0=\int_{\mathcal E}p_Wd\mu_g/Z_0\). No relative curvature estimate of this form is known; a bare unweighted small mean of \(U\) is insufficient.

## Same-history near-blind source comparison using the actual rooted block hierarchy

On each true width-\(b\) rooted transport cell, conjugate by the original coordinate tree. The block complement \(1-P_b\), \(P_b=Q_b^\dagger Q_b\), is exactly subtraction of the cell mean in that frame. For ordinary Neumann cube edges the product Poincaré bound is \(C b^2\). On each internal edge \(e=(x,y)\), the ordinary difference in the rooted frame decomposes into the actual covariant link difference plus \((\widetilde U_e-I)f(x)\), where \(\widetilde U_e\) is its straightened adjoint link. Define the actual diagonal \(\rho_b(x)\) by summing \(\|\widetilde U_e-I\|^2\) over adjacent internal edges (both endpoints, a harmless factor). For the real overlapping rectangle within each block, \(\widetilde U_e-I\) is a product minus identity of the original conjugated plaquette matrices in the associated width-one ribbon; its squared norm is bounded by \(\min(4,\ \#\mathrm{ribbon}\sum_{\mathrm{ribbon}}\|\mathrm{Ad}U_p-I\|^2)\). No product of expectations is substituted.

Consequently for any complete matrix of site rows \(F\) (including correlated fields and actual source coefficients), the deterministic same-cell estimate summed over all maintained cells is
\[
 \|(1-P_b)F\|_{\rm HS}^2
 \le C b^2\,\operatorname{Tr}F^\dagger(L+\rho_b)F .
\]
Use the true active cells; no estimate for a discarded unselected cell is silently asserted. For the low physical odd source matrix \(F=O_m1_{\{0<|D|\le s\}}W_-^{1/2}\), the native overlap form gives
\[
 \|(1-P_b)F\|_{\rm HS}^2
 \le C b^2[14s^2\|F\|_{\rm HS}^2+\| (W_{\rm geo}+\rho_b)^{1/2}F\|_{\rm HS}^2].
\]
Taking \(s=c/b\) with smaller fixed \(c\) absorbs the first error and proves
\(\|F\|^2\le C\|Q_bF\|^2+C b^2\|(W_{\rm geo}+\rho_b)^{1/2}F\|^2\). This targets the **actual** excited row even when a fixed terminal rank cannot capture the full moderate cluster. It makes the near-blind pressure a genuine curvature-weighted marked norm, not an unweighted modal count.

The original exact depth composition makes the full \(P_j=Q_j^\dagger Q_j\) decreasing projections. Hence the defects \(\Delta_j=P_j-P_{j+1}\) are orthogonal and
\[
 \|F\|^2=\|Q_b F\|^2+\sum_{j<\log_3 b}\|\Delta_j F\|^2
\]
if the hierarchy starts at the identity. The corresponding cross-mass inner product decomposes into the same paired detail blocks with *no cross-scale terms*, but each individual cross-mass detail need not be nonnegative. The same-mass comparison \(\mathcal B_m\asymp O_m^\dagger O_m\) is safe for upper budgets. This is genuine blocking of actual auxiliary/contact-normalized source transports, not identifying the image with a bare overlap at rough coarse links. Neither the curvature-return ratio nor the marked near-blind body estimate is known on the full physical shell; neither follows from the moderate bulk Weyl bound or closes a score.