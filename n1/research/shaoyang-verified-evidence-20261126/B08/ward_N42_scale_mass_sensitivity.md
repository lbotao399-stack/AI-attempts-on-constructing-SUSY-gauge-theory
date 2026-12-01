# N=42 original Ward mass: actual bare-scale jets and conditional output sensitivity

**Scope.** This prices finite bare mass/coupling derivatives of the original complete source, not the missing terminal-coupling jet. Inputs: [original mark identity and fixed-output response, PR158 at 9e1e1902](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9e1e1902bcf11ccf742f343225146f2ba6a837b8/n1/research/cliff40_20261126/13/coupled_physical_response.md#L187-L386); [PR81 physical full probe at t=N/3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_compact_ward_root/README.md#L42-L128); and the independently staged signed denominator and complete-source leases in ward_vacuum_measure_matching.md, ward_N42_full_source_symbolic_threshold.md and ward_six_channel_curvature_power.md. Actual numerical existence conclusions below depend on those explicitly identified quantitative fixed-N inputs.

Set N=42, t=14, V=N⁴, n=6V, D=9V−3 (normal scaling dimension; not Ward determinant), beta=4/g², b=log beta, kappa=beta/4. Retain the physical mass cap |m|≤1/2592 and all three complete, both projected source fields on the original periodic gauge/antiperiodic thermal contour.

## 1. Actual bare mixed marks and bounds

Let A_i(U,m) be one complete unnormalized two-gluino integrand including its physical clovers, spatial summation, spin projections, and its one complete centered time difference when prescribed. After Grassmann integration it is a full signed Pfaffian-minor expression. Define \(I_i=\int A_i e^{-\kappa S_W}\,dU\), \(U_i=N^{a_i}\kappa I_i\) for \(a_i=4\) on c and 5 on tau,s, and \(C_i=U_i/Z\) for the six scaled channels. The physical rows before Grassmann integration have no explicit beta or m. A mass derivative of A_i is exactly the complete original mass insertion −Sigma, with Sigma=1/2 sum lambda^T C_charge lambda; differentiating its whole minor polynomial automatically keeps coincident insertions and orientation. The global scale/coupling mark is the original kappa S_W, not a derivative of a truncated effective coordinate. For \(p=0,1\),

$$
 \partial_m^p U_i=N^{a_i}\kappa\int(\partial_m^p A_i)e^{-\kappa S_W},\quad
 \partial_b\partial_m^p U_i=N^{a_i}\kappa
       \int(\partial_m^p A_i)(1-\kappa S_W)e^{-\kappa S_W}.
$$

The 1 is differentiating the actual N-power times g^(−2) normalization. Similarly \(Z_{b m^p}=-\int(\partial_m^p P_m)\kappa S_W e^{-\kappa S_W}\). No factor from a coupling-dependent source may be silently dropped: these equations use the **original six independent rows**. If evaluated instead via the eliminated Ward defect \(B_0\), PR158's explicit \(-\beta^{-2}\) cubic contact and all its derivative/source contacts are required. \(B_0\) is not the terminal coupling coordinate B.

Here are crude but finite actual supplier caps, using no pointwise inverses or absolute sign assumption on the exterior. Let D0 denote the normal exponent D above, K_N the matched original pure leading coefficient, and C_co the verified actual-chart complement constant. The pure volume satisfies \(I_{\mathrm{pure}}(g')\le K_N (g')^{D0}(2\log(1/g')+620+C_{\rm co}/K_N)\) for \(g'\le r_*^2\): on central charts use \(P_m\ge P_0/2\) and the signed central comparison, and globally add the pure complement bound. In this formula P_0=P_m(1). With the staged vacuum margin \(Z\ge(1-1/8122)K_NP_0 g^{D0}\log(1/g)\), choose the proven fixed-bare bracket range additionally \(g\le r_*^2/2\), so \(g'=\sqrt2\,g\) is allowed. Since L=log(1/g)≥1 and \(P_0\ge21^{-n}\), set

$$
 \Lambda=2^{D0/2+1}(622+C_{\rm co}/K_N)189^n .
$$

This bounds \(9^n I_{\mathrm{pure}}(\sqrt2g)/Z\); it depends on the recorded explicit N42 constants, not on g or m within this range.

The paired directional Wilson hops have norm one, hence \(\|CD_W\|\le8+|m|\) on the real cap. On the complex mass circle of radius 1/n its norm is ≤9. The same bound applies to all used source minors by polynomial continuation: the Pfaffian is homogeneous degree n, and complete two-source cofactor degree n−1. The original clover source power gives \(|A_i|\le 12N^3 S_W\,9^{n-1}\) on that mass circle; the bound follows from the local clover-row product and uniform operator bound on all minors, with no real-sign step. Cauchy's formula then bounds \(|\partial_m^p A_i|\le36\,p!\,n^p N^3 S_W\,9^n\), and \(|\partial_m^p P_m|\le3\,p!\,n^p9^n\) (the extra factor three and degree slack simply make this bound conservative). These are uniform pointwise polynomial estimates, including singular configurations.

For x≥0 use \(x^j e^{-x}\le(2j/e)^j e^{-x/2}\), with constants <1 and <4 for j=1,2. Let \(M=36 N^8\Lambda,\ Q=3\Lambda\). Then the actual original integrals satisfy

$$
 \frac{|\partial_m^p U_i|}{Z}\le M\,p!n^p,\quad
 \frac{|\partial_b\partial_m^p U_i|}{Z}\le 5M\,p!n^p,\quad
 \frac{|\partial_m^p Z|}{Z},\
 \frac{|\partial_b\partial_m^p Z|}{Z}\le Q\,p!n^p .
$$

Only p=0,1 is needed. The \(S_W\) in the source makes the extra kappa harmless after the tilt, even for the mixed derivative, and no illicit product of individually normalized means was used. Using the physical value cap \(|C_i|<204\), exact quotient differentiation gives

$$
 T_m=Mn+204Qn,\quad T_b=5M+204Q,\quad
 T_{bm}=5Mn+6MQn+204Qn+408Q^2n
$$

as simultaneous upper bounds on the absolute six corresponding derivatives. In particular \(\partial_\beta C_i=\partial_b C_i/\beta\) and \(\partial_\beta\partial_m C_i=\partial_b\partial_m C_i/\beta\), a fixed-volume controlled decay in bare beta. These bounds are very conservative; they do not give a positive mass derivative or the sign of the mixed derivative.

## 2. Physical mass slope and root jets

Let \(D_* = C_{c1}C_{\tau2}-C_{c2}C_{\tau1}\) and \(H_* = C_{s2}C_{\tau1}-C_{s1}C_{\tau2}\). The original mass is \(F=H_* /(N D_*)\). The staged outward leading interval plus 1/20 channel control yields \(D_*>7696\) uniformly; the leading D*>7737 and each determinant changes by at most 40.605. The same perturbation preserves strict opposite H signs for m=−1/2592 and m=0. The actual rank and continuity give a fixed-bare zero; no uniqueness or \(F_m>0\) follows solely from this test.

For x=m,b, set \(R_x=4\cdot204 T_x\), \(R_{bm}=4(204 T_{bm}+T_b T_m)\). Then \(|D_{*,x}|,|H_{*,x}|\le R_x\) and similarly for the mixed derivative with \(R_{bm}\). For example the actual physical mixed derivative is

$$
 F_{\beta m}
   =\frac1{N\beta}\left[
       \frac{H_{*,bm}}{D_*}
       -\frac{H_{*,b}D_{*,m}+H_{*,m}D_{*,b}+H_*D_{*,bm}}{D_*^2}
       +\frac{2H_*D_{*,b}D_{*,m}}{D_*^3}
     \right].
$$

Substitute \(|H_*|\le2\cdot204^2\), the above R values and D floor for a finite outward cap on the actual admitted strip. At a zero the terms with bare H_* vanish but **the first-jet determinant terms do not**. At each such point separate *terminal output* estimates are still needed.

## 3. What a terminal output supplier would need

No actual \(\beta_0(\beta,m)\) extractor and signed second jets on this N42 endpoint strip are present in the staged #149/#150 record. The pinned original six rows bind only the bare derivatives above; treating the RG coupling as beta, or the output mass as m, is an additional hypothesis. If an actual admitted output B is supplied and a particular fixed-bare root is simple, write r(beta) for its local branch and G(beta)=B(beta,r(beta)). The sharp response identities (derivatives in bare beta) are

$$
 r'=-H_\beta/H_m,\qquad
 r''=-\frac{H_{\beta\beta}+2H_{\beta m}r'+H_{mm}(r')^2}{H_m},
$$

$$
 G'=B_\beta+B_mr',\qquad
 G''=B_{\beta\beta}+2B_{\beta m}r'+B_{mm}(r')^2+B_mr'',
$$

$$
 \frac{dm_*}{dB}=\frac{r'}{G'},\qquad
 \frac{d^2m_*}{dB^2}=\frac{r''G'-r'G''}{(G')^3}.
$$

Here H may be \(H_*\) or **any** nonvanishing smooth multiplicative rescaling of it: along the entire zero branch the product-rule terms cancel, including the ones needed to get r''. In contrast, away from the branch \(F_{\beta m}\) cannot discard denominator jets. For response \(\partial_m F\) at fixed *output* coupling, use \(F_m-(B_m/B_\beta)F_\beta\) only if \(B_\beta\ne0\). A second-order bound for \(m_*(B)\) needs H second jets and B mixed/second jets on the same chart, plus signed reserves for \(H_m,G'\). No terminal derivative, uniqueness, or physical output matching is reported here.

As an exact failure pattern for inference from values alone, on dimensionless b let \(H(b,m)=m+\epsilon(1+m)\sin(K b)\), D=1, with \(|m|\le\rho<1\) and \(\epsilon(1+\rho)<\rho\). Both strict opposite mass endpoint signs and positive fixed-b derivative persist uniformly, and the perturbation in H can be arbitrarily small. At b=m=0, the mixed jet \(H_{bm}=\epsilon K\) is arbitrarily large, and the fixed-output slope with \(B=b+m\) is \(1-\epsilon K\). This is an analytic control, not an alternative physical measure; it explains why the verified channel-value margin cannot be promoted by itself to transversality.

Run: python3 -I -B ward_N42_scale_mass_fixture.py

The exact fixture checks the original tilt/quotient product-rule bookkeeping and a second-order implicit branch control. It neither computes actual terminal derivatives nor re-estimates the Ward channels.
