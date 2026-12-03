# Transverse gauge logarithm from the same massive Majorana sea

Keep the same original AP Wilson–Majorana operator, bare mass \(m=-b/\beta_N\) with fixed \(b>0\), and \(g_N^2=4/\beta_N\). In the inverse effective gauge action \(-\log\operatorname{Pf}(C D_m)\), use a color-\(a\) spatial link-direction-one probe with periodic external momentum \(p=(2\pi/N,0,0,0)\). Call the Hessian coefficient divided by \(g_N^2\) \(\Pi^F_{11,N}(p;m)\), in \(U=\exp(g_N A^a T^a)\) with \(\operatorname{Tr}_{\rm adj}T^aT^b=-T_{\rm adj}\delta^{ab}\) (\(T_{\rm adj}=2\) for SU(2)). Then
\[
 \frac{\Pi^F_{11,N}(p;m)-\Pi^F_{11,N}(0;m)}{p_0^2}
  =\frac{T_{\rm adj}}{12\pi^2}\log(1/|m|)+O(1).
\]
The subtraction retains any finite toron curvature at exactly zero external momentum as a separate quantity. This is the Majorana contribution to transverse stiffness, not the full gauge beta coefficient; gauge and ghost loops are absent. The factor \(1/2\) relative to Dirac is from the original Pfaffian Hessian.

In detail the Hessian before the probe momentum subtraction is \(\frac12\operatorname{Tr}(G D' G D' - G D'')\) evaluated in the original orientation through the free invertible reference. The quadratic link vertex \(D''\) is independent of \(p_0\) for this spatial probe and cancels in the subtraction. In the exchange trace the charge contraction contributes \(-T_{\rm adj}/2\). Its small internal momentum leading trace is
\[
 \operatorname{tr}\left[\gamma_1
 \frac{m-i\gamma\cdot(k+p)}{m^2+(k+p)^2}\gamma_1
 \frac{m-i\gamma\cdot k}{m^2+k^2}\right]
 =\frac{4[m^2+(k+p)\cdot k-2k_1^2]}
 {(m^2+(k+p)^2)(m^2+k^2)} .
\]
The minus in the color contraction is essential. After the even time-momentum average the linear \(p_0\) coefficient vanishes. For \(|k|=r\ge |m|\) the quadratic \(p_0^2\) coefficient differs from its massless value by \(O(m^2/r^6)\). That massless coefficient is
\[
 \frac4{r^4}\big[-1+2n_1^2+2n_0^2-8n_0^2n_1^2\big],\qquad n=k/r.
\]
The four-dimensional spherical averages \(1/4,1/24\) of \(n_1^2,n_0^2n_1^2\) give \(-4/(3r^4)\). Multiplying the charge factor produces \(+2T_{\rm adj}/(3r^4)\); the angular measure \(1/(8\pi^2)\) gives the stated logarithm. The integrated mass error above \(r=|m|\) is bounded and the region below it costs \(O(1)\), using the uniform \(O(|m|^{-4})\) bound on the quadratic coefficient there.

For the claimed trajectory this coefficient applies to the **actual** AP internal fermion grid and actual periodic external \(p\). Indeed eventually \(|p|\le |m|/4\); the third derivative on the shifted line is bounded after multiplication by the other line by \(C(r^2+m^2)^{-5/2}\). The Taylor remainder divided by \(p_0^2\) therefore sums to \(O(|p|/|m|)\). Replacing the midpoint spatial vertices and original Wilson inverses by the leading trace for the purpose of the log costs \(O(1)\): the inverse difference at small \(r\) is \(O(r^2/(r^2+m^2))\), its second \(p\)-derivative is \(O((r^2+m^2)^{-1})\); combined with the other line the worst new quadratic integrand is \(O((r^2+m^2)^{-3/2})\), integrable. The leading differentiated continuum trace has gradient \(O((r^2+m^2)^{-5/2})\). Midpoint cell comparison of the actual time-shifted internal mesh with the integral thus costs \(O(1/(N|m|))\) and avoids imposing four-axis symmetry separately on that mesh. Cutoff collar and momenta away from zero cost bounded amounts.

This holds on the same formal bare-mass/stiffness trajectory as the [wave logarithm](one_loop_same_mass_thermal_wave_log.md) and the [local mass-insertion normalization](one_loop_thermal_mass_insertion_log.md). It is a finite perturbative stiffness input only: it supplies no uniform interacting signed coarse measure, gauge-field counterterm remainder or proof of a common critical RG orbit.
