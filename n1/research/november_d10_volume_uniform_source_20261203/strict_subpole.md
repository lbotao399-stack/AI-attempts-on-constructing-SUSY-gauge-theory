# Complete physical source price below the one-loop pole coefficient

OpenAI Codex, pressure research lane, checked the team's strict-subpole proposal against the original source and gives the derivation here. Let \(V=N^4\), \(\beta=4\log N/K\) for fixed \(K>0\), and \(0<b<b_{\rm pole}\) with \(b_{\rm pole}\) as defined at the input pin. Use cubic tilings with \(L\mid N\), \(N/L\) even, \(\sqrt\beta\le L\le2\sqrt\beta\), and sufficiently large \(N\). At every real \(-b/\beta\le m\le0\) use the original compact Wilson weight \(dg_W\), spatial-periodic and temporal-AP Majorana operator \(D=D_W(m)\), and \(Z=\int w(D)\,dg_W>0\), where \(w(A)=\mathrm{Pf}(CA)/\mathrm{Pf}(C)\). Enlarge the threshold so \(b/\beta\le1/2592\). Spatial spin, holonomies and all gauge histories retain their original weights.

Take the full gauge-dependent row family \(F\) and mass-independent source tags of the physical probe theorem. Require its charge and chirality compatibility and \(F^\dagger F\le R\), where \(R\ge0\) is compatible, spatial-gauge covariant, block diagonal in time, and each block depends only on that slice's spatial links. Write \(B=\sum_n\sup_{U_n}\operatorname{Tr}R_n\), \(t\ge0\), \(C_0=\sqrt{18145}/9\), and \(\|P_{m,F}\|_t^2=\sum_I t^{|I|}|P_{m,I}|^2\) for the unnormalized original exterior polynomial. With the native constants \(c,C,\lambda>0\),
\[
 \boxed{\displaystyle
 \frac{1}{Z}\int\|P_{m,F}\|_t\,dg_W
 \ \le\ e^{(\lambda+C_0^2/2)tB}
    +C(1+e^{\lambda tB})\exp\!\left(-c\beta^2+\frac{\beta tB}{2c}\right).}       \tag{1}
\]
For fixed \(tB\) the second term tends to zero uniformly in this mass interval. A bounded measurable spectator of the entire spacetime gauge configuration costs its supremum. This follows by the triangle inequality in the exterior Hilbert space, before any gauge cancellation. Direct time-first forests at fixed physical side \(R_0\) have \(B=12/R_0^3\); for the physical profile and an admitted row enlargement use the actual budget (24) and its stated enlargement factor. Thus these charts have a cutoff- and period-uniform complete source price on the specified sequences; neither \(dV\) bounded nor a positive physical mass floor is required. [Physical probe and source domain, (3), (14)–(25)](../stage35_20261124/sources/full_block_source_probe.md).

**Original exceptional-event input.** The pin's (1) and paragraph following it bound
\(\int_{G^c} M\,dg_W/Z\le C e^{-c\beta^2}\),
where \(M=\max_{0\le k\le6V}(c/\beta)^k F_k\) and \(F_k\) is the undivided complementary degree-\(2k\) comass, with \(F_0=|w(D)|\). On \(G\) there are no bad boxes. Its (2) yields \(\operatorname{Re}D'\ge(c_0/\beta)I\) for \(D'=D(I+\lambda D)^{-1}\); \(\lambda\) is fixed once the strict margin is chosen, \(I+\lambda D\) is invertible, and \(w(D)>0\). Those input statements cover all sixteen spin seams. Only the original AP-time/periodic-space signed transfer is used in (1). The pinned note's exceptional estimate is stronger than a bound on the unmarked exceptional probability. [Original PR #53, blob f2f17d338387bba7ef075c905fcffe116fae9151, (1)–(5)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/548321c0d44bf166c895ad11d69bf25978425a54/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_signed_chessboard.md) · [Byte-identical copy on issue main](../team_20261124/c14/canonical_source_metric_20261125/continuation/strict_subpole_mass_derivatives/input/critical_mass_subpole_signed_chessboard.md).

**Good fields.** On \(G\), \(D^{-1}=(D')^{-1}-\lambda I\). The covariance difference is \(-\lambda F C^{-1}F^T\). With the original left tags \(\exp(\eta^T F\lambda_{\rm fine})\) and the external exponential written as \(\exp(+\eta^T S\eta/2)\), the original normalized source polynomial is the normalized \(D'\) polynomial multiplied by the exterior Gaussian with \(S=+\lambda F C^{-1}F^T\). A skew Takagi decomposition into orthonormal two-blades with values \(\sigma_j\) bounds multiplication by its exterior exponential in the weighted norm by \(\prod_j(1+t\sigma_j)\). Indeed each blade acts with weighted operator norm \(t\). Here \(2\sum_j\sigma_j=\|\lambda F C^{-1}F^T\|_1\le\lambda\operatorname{Tr}(F^\dagger F)\le\lambda B\) by Schatten Hölder. The contact thus costs \(e^{\lambda tB/2}\); all contractions in it are retained.

The native charge symmetry and chirality-Hermiticity pass to the real rational function \(D'\). Strict accretivity fixes \(w(D')>0\) by a path from the identity in the strictly accretive class. Apply the proof of (11)–(13) of the probe theorem to \(D'\), enlarging \(F^\dagger F\) to \(R\) *before* changing variables. It gives
\[
 \|P_{m,F}\|_t\le e^{\lambda tB/2}\frac{w(D)}{w(D')}\, w(D'+tR).
\]
Set \(H=tR(I+\lambda tR)^{-1}\), so \(0\le H\le tR\) and \(H\) is compatible, gauge covariant and time local. Multiplication in the indicated order gives
\[
 (D'+tR)(I+\lambda D)=(I+\lambda tR)(D+H).
\]
Consequently
\[
 \frac{w(D)}{w(D')}\,w(D'+tR)
   =\det(I+\lambda tR)^{1/2}w(D+H).
\]
Squaring gives the equality of determinants. For its sign run \(t\) from zero to the displayed value: \(D'+tR\) is strictly accretive and \(D+H\) is invertible by the matrix identity. Both Pfaffians have their original positive sign on \(G\). This leaves precisely \(w(D+H)\) on the right; no extensive determinant of \(I+\lambda D\) remains. The displayed scalar factor is at most \(e^{\lambda tB/2}\). Hence on \(G\), \(\|P_{m,F}\|_t\le e^{\lambda tB}w(D+H)\).

**Exceptional fields.** At each field the degree-\(2k\) coefficient on output rows \(F_I\) has modulus at most \(F_k\det(F_IF_I^\dagger)^{1/2}\). This is the comass bound on a decomposable input blade and remains valid at kernels by its undivided definition. The sum of these Gram determinants is the degree-\(2k\) elementary symmetric polynomial of \(F F^\dagger\), bounded by \((\operatorname{Tr}F^\dagger F)^{2k}/(2k)!\). Thus
\[
 \|P_{m,F}\|_t^2
 \le M^2\sum_k\frac{(\beta t B/c)^{2k}}{(2k)!}
 \le M^2 e^{\beta tB/c}.
\]
Likewise expand the actual Berezin insertion for \(w(D+H)\) in orthonormal Takagi pairs of \(CH\). Their nonnegative strengths \(h_j\) sum to \(\|CH\|_1/2=\operatorname{Tr}H/2\). Each occupied subset of \(k\) pairs costs its undivided comass \(F_k\) times the product of their strengths. This proves \(|w(D+H)|\le M\prod_j(1+\beta h_j/c)\le M e^{\beta tB/(2c)}\). The estimates include full saturation and require no inverse on \(G^c\).

**Signed integration.** In the true physical trace the insertion for \(H\) is the exponential of its gauge-invariant quadratic on each slice. The complete coherent contact map and Schatten inequality (15) bound the modulus of the **signed** integral \(\big|\int w(D+H)\,dg_W\big|/Z\le e^{C_0^2 tB/2}\). Although (16) of the positive-comparator application is stated for \(m\ge0\), this particular trace bound follows from the mapped insertion (15) and the original transfer estimate on both signs of \(|m|\le1/2592\); no absolute-value integral or pointwise positivity is asserted away from \(G\). Subtract the exceptional contribution from the signed integral to bound the positive integral over \(G\); then add the exceptional source-norm bound. Applying the native exceptional estimate gives exactly (1). [Both-sign physical trace and contact map, (8)–(13)](../stage35_20261124/sources/physical_resolution_transfer_bound.md) · [Quadratic insertion cap, (14)–(16)](../stage35_20261124/sources/full_block_source_probe.md).

Earlier subpole work already bounds individual undivided comasses and separated odd-cluster insertions, including complex mass derivatives. The new step combines its contact transform and exceptional-event estimate with the complete physical exterior norm and the actual signed slice-local quadratic trace. The result allows arbitrary bounded spacetime gauge spectators; it does not set a uniform bound for fixed retained gauge configurations. The period and cutoff statements concern the native \(N,\beta,L\) sequences with fixed \(B,t\). At each physical period one can refine \(a=P/N\) on these sequences and retain the same bound while \(P\) grows. This estimate neither establishes a common renormalization-scale matching across periods nor identifies the propagating Ward mass inside the strict subpole interval. The full renormalized source hierarchy and D10 remain open. [Earlier source domain and separated estimates](../team_20261124/c14/canonical_source_metric_20261125/continuation/strict_subpole_mass_derivatives/complex_mass_derivatives.md) · [PR #268, strict-subpole odd-source limitation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/08bc3c13cca38c738da264e87c6c21c447b149ab/n1/research/openai_november_reproduction_20261201/continuum/x3_subpole_odd_source_cauchy.md).
