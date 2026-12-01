# Spin-resolved magnetic test for the fixed negative Ward endpoint

Use the original folded real positive-gap space in
[#277's endpoint identity](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/0fa46f63364b291abf68f50a4f096535064f5f64/n1/research/october_route_20261125/l1_lean_interface/november_physical_input_audit.md#L100-L237).
The time lags, paired thermal orientations and full common-momentum
sum are unchanged; the two factors in an original Ward wedge are
still integrated independently. On this space let
\(u=e+b\), \(\Gamma=\gamma_0\), \(K=\coth(tE/2)\),
\(G=(u,u)>0\), \(j=(u,\Gamma u)\), \(d=(u,K\Gamma u)\),
and \(w=GK\Gamma u-du\). Then \(-P/Z_N^2=(w,b)\).
Here \(b\) is the complete original magnetic mark, not an
electric-minus-magnetic substitute. Zero gaps have zero centered
weight but remain in ordinary \(c_2\) donor moments.

Set \(u_\pm=(1\pm\Gamma)u/2\), \(g_\pm=(u_\pm,u_\pm)>0\),
\(H_\pm=(u_\pm,Ku_\pm)\), \(m_\pm=(u_\pm,b)\).
The two scalar magnetic mixed reads may equivalently be
\((u,b)\) and \((u,\Gamma b)\), computed with the folded
orientation, not with an unmatched reversed spin block.
Let \(\perp\) project off both \(u_\pm\). Put
\[
 C=G(u,\Gamma b)-j(u,b)
   =2g_+g_-\big(m_+/g_+-m_-/g_-\big),\qquad
 B=G(H_++H_-)-dj.
\]
Exact projection gives
\[
 -P/Z_N^2=\frac{B}{4g_+g_-}C+(w_\perp,b_\perp),\quad
 \|w_\perp\|^2=G^2
 \left(\|K\Gamma u\|^2-\frac{H_+^2}{g_+}-\frac{H_-^2}{g_-}\right).
\]
Indeed the two parallel coefficients of \(w\) are
\(GH_+/g_+-d\) and \(-GH_-/g_--d\), and
\(B=2(g_-H_++g_+H_-)\). Subtracting these parallel components
leaves only the within-spin variance of the thermal factor.
If either spin channel vanishes, \(C=0\) and this test supplies
no strict sign. The general residual norm before projection
is \(G^2\|K\Gamma u\|^2-Gd^2\), with the square on \(d\).

Here is a strict sufficient test using actual original quantities.
Set \(\Delta=d-j\), let \(g_\sigma\) be \(g_+\) for \(\Delta\ge0\)
and \(g_-\) for \(\Delta<0\), and \(M\) a certified magnetic
norm upper on this same space. Use the existing
[midpoint estimate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_bv_relative_thermal_20261201/thermal/complete_midpoint_thermal_control.md#2-sharp-midpoint-bound-for-the-complete-second-moment)
in its original normalization. Define
\[
 V_{\mathrm{up}}
 =\frac{2c_2(\lfloor N/2\rfloor)}t-2|\Delta|-\frac{\Delta^2}{g_\sigma},
 \qquad
 M_{\mathrm{up},\perp}=M-\frac{m_+^2}{g_+}-\frac{m_-^2}{g_-}.
\]
The midpoint bound and \(H_\pm=g_\pm+x_\pm\) with
\(x_\pm\ge0,\ x_+-x_-=\Delta\) justify the first upper bound:
the sum of the two weighted squares is minimized by setting
the smaller of \(x_+,x_-\) to zero. The same observation gives a
simultaneous gain in the leading contrast coefficient,
\[
 \frac{B}{4g_+g_-}\ge 1+\frac{|\Delta|}{2g_\sigma}.
\]
The projection residual of \(b\) is its exact norm minus its two
parallel squared coefficients, which proves the second upper bound.
With consistent upper inputs both upper bounds are nonnegative.
One may use the merged
[original magnetic majorant](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2bc49aaff6fcbe8e9540c05a3938772989327073/n1/research/november_majorana_transfer_20261201/simultaneous_spatial_tilt.md)
equation (21), with \(M=2108/[25(1+m)t\beta]\) using its complete derivative-Gram reading \(M\ge\|b\|_D^2\). The two adjacent transfer factors convert the single-source matrix element to the folded two-step vertex; the factor \((\lambda_r\lambda_s)^2\) in the square converts the folded weight to equation (19) of that donor. In particular
\[
 C>0,\quad
 \left(1+\frac{|\Delta|}{2g_\sigma}\right) C
   >G\sqrt{V_{\mathrm{up}}M_{\mathrm{up},\perp}}
 \ \Longrightarrow\ P<0 .
\]
The proof is the exact identity followed by Cauchy–Schwarz, not a
sign comparison of positive transfer weights. The bound on the
positive parallel coefficient improves the weaker prefactor \(1\)
whenever the signed thermal excess \(\Delta\) is nonzero. This
reduction is to be tested at the actual \(m=-1/2592,\ t=N/3,\
\beta=4\log N\) endpoint. Neither the sign of \(C\) nor the
uniform relative margin has been obtained. A restricted Cartan
root or scalar reference variance is not the missing input.

If joint original electric and magnetic norms are available, the
[shared leakage form](FOLDED_MAGNETIC_SHARED_LEAKAGE.md) replaces the
two signed mixed reads by a single positive, orientation-resolved
readout. It also includes the scalar-budget obstruction.
