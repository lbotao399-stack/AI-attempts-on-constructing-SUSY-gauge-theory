# B08.5: original blocked stationary tree and its soft quartic normalization

Use a fixed full ternary width \(b=3^j\), in the original local transported block frame of the regular AP fixed-chart analysis. Take \(N\) divisible by b. Keep the exact original block contact and all its coarse coordinates. At every invertible microscopic history the *fixed-history* coarse source covariance is \(G_{b,U}C_c^{-1}\), with
\[
 G_{b,U}=c_b I+b^{-1}Q_U D_U^{-1}Q_U^\dagger,\quad
 c_b=(1-b^{-1})/2,\quad F_{b,U}=G_{b,U}^{-1}.
\]
This is the physical frame and normalization of the complete-source result in #410. It is not the inverse of the integrated two-source matrix before averaging. The massless identity \(\Re D_U^{-1}=I\), with full coisometry, makes \(G_{b,U}\) uniformly accretive in the regular chart. The fixed-history normalized source functional is the exact Gaussian \(w_{b,U}(j)=\frac12j^T G_{b,U}C_c^{-1}j\) and the actual gauge weight includes the original fine oriented Pfaffian. By contrast the after-gauge connected generator is not Gaussian.

The 23:12 even nilpotent stationary proof applies unchanged with skew \(A_{b,U}=C_c F_{b,U}\), not \(C_f D_U\): use free-amputated \(j=A_{b,0}\xi\), the actual anchored local-frame pointwise source bounds from 19:42–20:42, and the same weighted internal contractions. For each fixed degree \(2k\),
\[
 \beta^{k-1}\Gamma_{b,2k}(x)
  = \left[\operatorname{stat}_\theta
      \left\{-S_W(\theta)+\tfrac12 x^T C_c F_{b,U(\theta)}x\right\}\right]_{2k}
    + O_{\mathrm{anchored},b,k}(\beta^{-1}).
\]
The two stationarities still commute degreewise; the fixed-history inverse exists with the specified contact, so no change of measure or contact term is made. This does not give a single uniform estimate as b or the chart grows.

**Direct test at width b.** On the original one-spatial-link regular chart let \(V_a=\partial_aD|_0\). Differentiating the exact pointwise inverse gives
\[
 \partial_a F_b
   =b^{-1}F_{b,0}Q_0 S_0 V_a S_0 Q_0^\dagger F_{b,0}
    -b^{-1}F_{b,0}\big[(\partial_a Q)S_0Q_0^\dagger
                     +Q_0 S_0(\partial_a Q)^\dagger\big]F_{b,0}.
\]
All derivatives of the literal local transported Q are retained. They will vanish in the particular soft test limit for a controlled reason, not by discarding the Wilson line terms. Use the same unnormalized AP cosine near the patched link as previously, now sampled on coarse block centers with the same physical fundamental wavelength, with a color/spin test of fixed norm per site. At flat identity each fine site in a block appears in \(Q_0^\dagger\) with coefficient \(b^{-2}\) (normalized average of \(b^4\) sites). At small fine momentum \(p\) the folded coarse covariance is dominated by the *single* physical branch \(b^{-1}D_0(p)^{-1}\): its coefficient is 1 at zero and smooth; the other fixed many aliases are uniformly bounded because free overlap has no doubler poles. Hence \(F_{b,0}\) has amplitude \(O_b(|p|)\), and on either free source leg \(S_0Q_0^\dagger F_{b,0}\) on this low wave approaches \(b\,b^{-2}=b^{-1}\) times the fine unnormalized cosine. To see this, multiply the inverse of the singular physical coarse term by \(D_0(p)^{-1}\); the regular contact/alias terms cost \(O_b(|p|)\). The finite aliases outside that branch cost the same because their fine inverse is bounded. Both local left and right legs follow either the paired Fourier computation or the exact skew charge transposition. The transport derivative terms have an external \(F_{b,0}\) with \(O_b(N^{-1})\) amplitude at a fixed supported block and the opposite free-amputated leg bounded as above, so they are \(O_b(N^{-1})\) on the test.

Thus the literal two-leg local link vertex in these coarse soft test coordinates is \(b^{-3}\) times \(\gamma_\mu\operatorname{ad}(T_a)/(2M)\), up to \(O_b(N^{-1})\). The factor is the original \(b^{-1}\) in \(G_b\) times the two \(b^{-1}\) free source legs. Here M is the free Wilson kernel mass, not the Hessian of the chart, and \(T_a=-i\sigma_a/2\). Use the same dual \(C_c\gamma_\mu\) spinors on colors 1 and 2 and order \(\zeta_1,\zeta_2,\chi_1,\chi_2\). The one-link Wilson Hessian is still \((3/2)I\). The genuine blocked Legendre quartic then has the exact scaling limit
\[
 [\zeta_1\zeta_2\chi_1\chi_2]\,\beta\Gamma_{b,4}
    =-\frac{b^{-6}}{6M^2}+O_b(N^{-1}+\beta^{-1}).
\]
This compares the original fixed-b terminal normalization and the microscopic normalization, giving a nonzero test at every fixed full width. It says nothing about a joint \(b,N\) limit, general gauge backgrounds, an unconditioned physical quartic or the ambient local renormalized soft mass. No score credit.

Independent audit confirmed the charge transpose on the two legs, pointwise source inverse and contact, exact coisometry factor, transport derivative suppression, and the physical Grassmann sign. A separate floating free alias replay for b=1,3,9,27 at N=1080 and 3240 agreed with the principal factor b^-1 and the vanishing secondary aliases; the asymptotic proof uses the exact Fourier pole.