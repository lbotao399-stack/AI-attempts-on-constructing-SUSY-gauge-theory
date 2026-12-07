# X3: ambient spectral reduction to compensated vacuum pressure

This removes almost all of the deepest regular pole configurations quantitatively without a gauge aperture or neutral genericity theorem. It gives a new volume gain on the sole isolated two-soft term and on the **actual exact neutral** raw term, even if an exact singular set has positive Haar measure. All fields, relative Pf orientation and original two chiral epsilon marks are retained. The compensated partition comparison needed at the end is not proved here.

## Positive coefficients and compensated spectral control

On a regular native field let \(\sigma_1\le\sigma_2\le\cdots\) denote one singular mode per chiral quaternion pair, so \(\sigma_j<1\) represents four complex original D slots, two per chirality. (Slots at 1 have zero centered inverse and may be omitted.) The original crossed \(B=D^{-1}-I\) has the singulars
\[
 \rho_j=\sqrt{1-\sigma_j^2}/\sigma_j
\]
with complex multiplicity two in each indicated crossed direction. The exact physical positive mass law is
\[
 p_m=p\prod_j(1+m^2\rho_j^2).
\]
Here \(D_m=mI+(1-m)D\), which is the original physical mass law, not the additive spectral mass. Define \(a_i(U)=[(m^2)^i]p_m(U)\) and \(A_i=\int a_i(U)\,d\mu_{\rm gauge}(U)\). On the regular sea these coefficients are nonnegative, and the exact product on zero strata gives the same positivity; at neutral mixed q=(2,2) one has \(a_1=p_{\rm red}\), \(a_2=p_{\rm red}\sum_{j\ {\rm hard}}\rho_j^2\).

Use the already introduced compensated comparison
\[
 G_k(m)=\prod_{j=1}^k p_{\sqrt{j}m}^{(-1)^{j+1}\binom{k}{j}}
\]
at fixed integer \(k\ge1\), \(k m^2\le1\). Per regular chiral quaternion pair its multiplicative factor relative to \(p\) is \(h_k(x)\), \(x=m^2\rho^2\), with
\[
 \log h_k(x)=\int_0^\infty e^{-u}(1-e^{-xu})^k\,{du\over u}.
\]
In particular \(1\le h_k(x)\le1+x\). Moreover \(h_k(x)\ge c_k x\) for all \(x\ge0\): the binomial mass product has exponents summing to one and its ratio to \(x\) tends to the explicit positive constant \(\prod j^{(-1)^{j+1}\binom{k}{j}}\) at infinity; the bound on the rest follows by positivity and continuity. Thus
\[
 \sup_{\rho\ge0}{\rho^2\over h_k(m^2\rho^2)}\le C_k m^{-2},\qquad
 \sup_{\rho\ge0}{\rho\over h_k(m^2\rho^2)}\le C_k m^{-1}.
\]
On a mixed exact quartet there is instead the exact factor \(c_k' m^2 p_{\rm red}\) times the same product for the positive spectrum. This follows directly from the positive masses in the compensation defining \(G_k\); no massless determinant ratio is taken at a zero.

## Regular configurations except a single repeated deep quartet

Fix \(0<\delta\le s\le1/2\) and delete the original covariance band \(\sigma<\delta\). On the regular sector \(\sigma_2\le s\) the full cubic and its high truncation are each bounded after multiplying by \(p\) by \(C p\rho_1^2\rho_2\), using exterior power three of the crossed block: the same quaternion pair cannot consume more than two complex singular entries. Since \(\rho_2\gtrsim s^{-1}\), this is at most
\[
 C s\,p\rho_1^2\rho_2^2\le C s\,a_2(U)\le C_k s m^{-4}G_k(m)(U).
\]
This covers even configurations where the second quartet is not below \(\delta\), as long as it is below the distinct threshold \(s\).

On the remaining regular affected sector \(\sigma_1<\delta,\ \sigma_2>s\), there is precisely one isolated soft quartet. The regular one-soft term is bounded by \(C p\rho_1\rho_2^2\le C\delta p\rho_1^2\rho_2^2\) since \(\rho_1\gtrsim\delta^{-1}\). The all-three soft term vanishes by its complex crossed rank two. The no-soft term cancels in the deletion difference. Hence the same \(C_k s m^{-4}G_k\) (or \(C s a_2\)) bound accounts for every regular term other than **twice using that one isolated quartet**. No link aperture or exceptional gauge distribution entered this argument.

## Full ambient volume gain on the isolated two-soft and the exact mixed terms

Let \(P_{\rm soft}\) be this true rank-four pointwise pocket. Put \(r_x=\operatorname{tr} P_{\rm soft}(x,x)\), where the trace includes all spin and color. In each of the original chiral epsilon contractions at x and y, the two-soft wedge has norm at most \(C r_x\) or \(C r_y\), respectively, by the exterior square and the Hilbert–Schmidt local restriction. Here \(0\le r_z\le4\). The one remaining hard crossed line is bounded by \(\rho_2\). Thus the **undivided** two-soft original raw term obeys
\[
 |{\cal R}_{\rm iso}^{\rm raw}|\le C p\rho_1^2\rho_2\,r_xr_y
 \le C r_x\sqrt{a_1a_2}
 \le C_k r_x\,m^{-3}G_k(m).
\]
The same argument applies at an **exact** mixed (2,2) kernel: saturation takes two exact modes at each original mark, its remaining restricted hard line is bounded by the largest positive-spectrum \(\rho_j\), and \(p_{\rm red}\rho_h\le\sqrt{a_1a_2}\). The exact compensated factor \(c_k'm^2p_{\rm red}\) and one positive-mode inverse factor yield the same \(m^{-3}G_k\) bound. If the restricted hard covariance vanishes the estimate is immediate. Other exact index/nullity strata have no raw term for this original opposite-chiral source by the preceding chiral saturation identity. No measure-zero assumption for those sectors has been used.

All bounding weights above, the spectral sector indicator and \(P_{\rm soft}\)'s rank constraint are genuinely translation-equivariant on the native AP law. In particular movement of the spin AP seam under translations is by a unitary sign frame and does not affect ranks or \(r_z\). For either nonnegative weight \(W(U)\) on the corresponding translation-invariant sector,
\[
 \int W(U)r_x(U)\,d\mu_{\rm gauge}(U)
   ={1\over V}\int W(U)\sum_z r_z(U)\,d\mu_{\rm gauge}(U)
   ={4\over V}\int W(U)\,d\mu_{\rm gauge}(U).
\]
Only an upper bound was translated; the original physical observable on the left still uses the two **fixed literal marks**. Using \(r_y\le4\) therefore gives a genuine factor \(V^{-1}\) without an independence assumption, even if the exact mixed stratum were Haar-positive. An alternative exact susceptibility upper is \(CV^{-1}\sqrt{A_1A_2}/Z_0\) by Cauchy–Schwarz.

## Quantitative consequence and current limit

Write \(Z_{G_k(m)}=\int G_k(m)\,d\mu_{\rm gauge}\), and \(Z_0\) the original physical massless partition. The full omitted deepest regular part (all phases) plus the full original exact-neutral raw contribution now satisfies
\[
 |{\cal R}_{\rm deep}|\le C_k \left(s m^{-4}+ V^{-1}m^{-3}\right)
                  {Z_{G_k(m)}\over Z_0},\quad 0<\delta\le s\le1/2.
\]
This is also an absolute-expectation bound on the omitted raw terms in their respective regular and singular pieces. At physical reference \(m=1/N\) it is \(C_k(N^4s+N^{-1})\,Z_{G_k(1/N)}/Z_0\). In particular taking \(s=N^{-5}\) would suppress the deepest \(\delta\le N^{-5}\) and exact residue to \(o(R^{-9})\) if one proves the quantitative compensated comparison \(Z_{G_k(1/N)}/Z_0=o(N/R^9)\). Compensation is essential for any plausible polynomial comparison: the ordinary \(p_{1/N}\) partition already has a leading free ultraviolet mass-volume cost, whereas the exact \(h_k\) factors cancel it at \(k>2\) using the native four-dimensional free count. The current upper \(G_k\le p_{1/N}\) and genuine bulk pressure supply only a stretched exponential relative bound \(\exp(CV\alpha)\), not the needed polynomial estimate.

Even with this current pressure, the first class of terms (two quartets below s or only one soft occurrence) is genuinely suppressed uniformly if \(s=\exp(-K V\alpha)\) for sufficiently large fixed K (and \(\delta\le s\)). The volume bound on the exceptional isolated repeated quartet and exact-neutral residue is the remaining compensated pressure issue. Nor does the result cover the intermediate bands between established logarithmic scales and \(N^{-5}\). No full sign or score is claimed.
