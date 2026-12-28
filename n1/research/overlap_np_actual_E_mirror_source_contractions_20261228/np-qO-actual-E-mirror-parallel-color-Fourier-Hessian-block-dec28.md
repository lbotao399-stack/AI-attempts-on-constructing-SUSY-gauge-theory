# Actual E-mirror parallel-color Fourier block: mixed affine² and periodic source Hessian at the first Wilson step

Primary immutable November PDF blob 693327be07b624cd7c98344da10f6c6bab533fbb, repo yang-mills-group/OpenAI-informal-20261115 commit 6ca21d98b4022263fd7f2a3de5b5913b8495ee02: §7.1 actual centered weights and rooted predictor, (8.2)-(8.3), (8.35), (9.22), Lemma16.1 exact Wilson startup. Use the previously independently reviewed E mirror clover normalization and physical unit conversion (the h_E sensitivity note). This assesses a specific nontrivial Fourier block of that actual local contraction, not another one-mode fourth power: twice the affine background and two open Fourier derivatives. It is not the full h_E; transverse colors, other momenta and the selected inherited history remain.

## 1. Exact E test and stationary modes
The test is the original mirror Cartan affine background in unit angular quaternion e: F01=+epsilon b, F23=−epsilon b, other planes zero, b=t_s/4 for the original physical test B01=+1/2, B23=−1/2 in the T color convention. Take a Landau gauge with coarse A0 proportional to y1, A3 proportional to y2, signs chosen to give these curvatures. The actual fine affine stationary direction has the corresponding slopes divided by L²; exact nonlinear matching follows also from the actual Cartan translation argument. Keep the affine background as a lifted Taylor test of the original exponentially localized action; its derivatives are true moments, not a periodic arbitrarily varying flux. The additional two coarse perturbations are eta e^{ipy1} and zeta e^{-ipy1}, p=π/2, in a single link direction. Use a coarse period divisible by four and sufficiently large for the actual finite geometry. Real and imaginary polarizations recover these mixed coefficients by complex multilinearity of the real analytic map.

At-flat source Hessian of the literal E_L clover square in unit Lie coordinates is 8/t_s² times L1*L1−L2*L2, and for momentum only along axis 1, L1 reads direction i=0 and L2 reads direction i=3 (from the −F13 term). Their squared clover multipliers both equal (cos(p/2) 2 sin(p/2))²=1. All other components of those rows vanish at this p. Thus comparing i0 and i3 exactly compares the appropriate E-mirror Fourier block for the one parallel Cartan color.

For L3,J6 the fine stationary linear modes on either direction are \(u_\pm(x)=\sum_l a_l e^{\pm i k_l x_1}\), with \(k_l=\pi/6,5\pi/6,-\pi/2\), actual transverse filter \(Q_l=3((1+2\cos k_l)/3)^6\), and \(D_l=2-2\cos k_l\). All aliases in other axes vanish from the actual centered filter. Actual quadratic covariance and stationary response:
\[
 G=3^{-4}\sum_l Q_l^2/D_l,\quad K=(\kappa^{-1}+G)^{-1},\quad a_l=3^{-4}KQ_l/D_l,\quad m=GK.
\]
The rooted gradient correction is harmless in this transverse block; equivalent actual i-bond translation invariance, reflection and color argument gives the literal linear Q, and its transpose on the divergence-free coarse mode agrees since the coarse gradient is killed. For any even centered weight and p in this mode, the resulting solution is exactly the transverse stationary Fourier solution of (8.35),(9.22). At the actual full top Wilson step, the complete cubic exchange vanishes for all these combined Cartan external directions: invariant f_B lies along e by the stabilizer and the entire homogeneous cubic Cartan restriction vanishes by color inversion. The stationary quartic is therefore direct P4 on the combined affine and periodic linear fields, in the true covariant joint chart. Left logarithmic perturbations commute in this parallel-color block, so no BCH correction occurs. The affine/mode mixed Fourier coefficients are well defined on the cover: after the gauge-covariant Cartan simplifications below, all per-cell mixed coefficients are independent of affine origin and the eta zeta product cancels its periodic phase. Thus this calculation has neither arbitrary nonquantized periodic background nor a local-density telescoping choice in the mixed coefficient.

## 2. Actual generated quartic mixed derivative
On the i0 arm all fine fields are invariant under translation along directions 0 and 3. The corresponding actual two rooted frames cancel in the commuting samples for bonds in these directions. For the remaining two directions (1 and 2), simultaneous reflection of 0 and 3 about the root followed by color inversion preserves the entire configuration and fixes the bond; the actual predictor is therefore identity on the strict near-identity Cartan branch. This symmetry works for any fine field in the two displayed Landau components independent of 0 and 3, at every root. Thus for the i0 variation the sole relevant nonlinear noise phase combines the affine 01 background and the periodic mode, while the 23 background is matched and does not change that noise.

At a fixed coarse root set Z=Y/3, Y the original one-coordinate J-fold smoothing law. Write \(V_\pm(Y)=3u_\pm(Y)\), include the factors \(e^{\pm i p y_1}\) for a translated root, and let \(\mu_\pm=m\). The exact original nearest-group mean for the i0 bond has its outer affine phase and the additional analytic phase of
\[
 E\exp i[\epsilon b Z+\eta V_++\zeta V_-].
\]
For the complex polarizations use the real-analytic extension of phase via (log E e^{iW}−log E e^{-iW})/(2i). The mean is real at zero perturbation and the cubic phase is −E[(W−EW)^3]/6. The term epsilon²eta is therefore \(-b²\operatorname{Cov}(Z²,V_+)/2\); here EZ=0. The corresponding opposite coefficient is its conjugate. The periodic mismatch at degree one is \((m-1)(\eta+\zeta)\) with the translated exponential factors, and the affine mismatch is zero. In eta zeta the cross factors cancel by opposite momenta. The centered law makes the covariance real; putting C=Cov(Z²,V_+), the exact epsilon² eta zeta coefficient of the noise action divided by b² is
\[
 N=-\kappa(m-1)C.
\]
The pure chord fourth power contains no epsilon because there is no affine mismatch. This includes the actual nonlinear angle, not its flat replacement.

On the i3 arm, the periodic variation depends on x1 while the 23 background depends on x2. The centered box probability is the product of the one-coordinate convolutions; thus its exact commuting bond mean factors into separate x1 and x2 phase averages. The phase adds, and its mixed affine²-periodic derivative is identically zero. The other background bond stays exactly matched. Non-i0/i3 directions are identity by the same simultaneous reflection/color argument. Therefore the entire mixed noise coefficient on i3 is zero.

The literal Wilson plaquette angle on i0 for plane01 is its affine constant epsilon b/L² plus the two fine periodic differences. The quartic coefficient epsilon²eta zeta from −theta⁴/24 is −b²/(2L⁴) times the sum of squared periodic fine difference. Per coarse cell the actual count L⁴ and alias orthogonality cancel the L^-4, giving coefficient divided by b²
\[
 W=-\tfrac12\sum_l D_l|a_l|^2.
\]
On i3 the varying plane13 has zero affine background, while plane23 does not vary at all (the perturbation is independent of x2); there is no mixed Wilson contribution. This treats all plaquettes, all bonds, and the vanishing full cubic exchange. Hence actual E1-minus-E2 mixed stationary Hessian coefficient in this Cartan parallel-color block is \(b² T\), \(T=N+W\), not just an individual direct-noise subset.

## 3. Exact normalized source-Hessian lower pieces in this block
The equal magnitude and opposite affine clover curvatures in planes01/23 cancel the left self-dual clover background exactly, including sine factors. On the two modes in question the source left Hessian reads the differential of L1/L2 only. On i0 it carries the square cosine factor cos²(epsilon b), because the 01 plaquette angular derivative is multiplied by cos(epsilon b); on i3 the L2 plane13 background is zero and no cosine change. Thus at order epsilon² the contribution K^O_2:K^S_0 in this single color and p block is −8b²K/t_s². There is no linear-background source-Hessian term here (the sine squares have even linear-response cosine and L background exactly zero). The same-color action is even under simultaneous Cartan inversion, with no cubic restriction. Therefore K^O_1:K^S_1 is zero on these two directions. At-flat source Hessian multiplying the mixed stationary quartic gives 8b²T/t_s². With b=t_s/4, the contribution to the desired coefficient (the Taylor epsilon² rather than twice the derivative) is
\[
 \boxed{\mathfrak h_{E,\parallel}(p)=\tfrac12(T-K)} .
\]
This is one discrete Fourier summand **before the common inverse coarse-volume factor** in the full trace. The conjugate p has the same summand. It is not the result of summing all momenta or all colors. Its sign cannot be used to infer the sign of the full trace.

## 4. Directed exact numerical fixture
For L3,J6 and κ=1 structural, all values are in the ordered field Q(sqrt3), because the actual fine cosines are at multiples of π/6. The portable checker enumerates the exact 3^6 smoothing weights, computes V_+ real even part from those exact cosines, checks m=GK, m−1=−K, EZ²=4/9, and the strict inequality C<0. It bounds any Q(sqrt3) expression by comparisons of rational squares, so no floating-point assumptions. Results:
- N in (−0.0490659980, −0.0490659979);
- W in (−0.0006466373, −0.0006466372);
- T in (−0.0497126353, −0.0497126352);
- quartic part T/2 in (−0.0248563177, −0.0248563176);
- complete parallel-color summand (T−K)/2 in (−0.4654112713, −0.4654112712).

All endpoints are exact rationals, not midpoint estimates. This is a genuine nonzero actual E-mirror contraction block of the original first-step classical stationary program, including the source Hessian lower terms in that block. L3,J6,κ1 is a real finite kernel fixture, not evidence that the selected delayed construction uses those values. The actual higher inherited base/action, nonparallel-color flavor and mixed Fourier blocks at other momenta are not covered. Neither the quantum mean-vector/source pairing nor the actual physical singleton normalization is changed or asserted.

## Independent audit
Independent 944_ward_math: narrow ACCEPT p=π/2 i0 versus i3 clover rows multiplier squared1, actual aliases and L^-4 transpose, mixed central cumulant −b²Cov/2 and cross eta/zeta yield N=−κ(m−1)C. Wilson 12/24 and L⁴ count/alias orthogonality give W=−½ΣD|a|², i3 independent coordinates/plane no mixed. Source b=t_s/4, cosine² lower contribution −8b²K/t_s², cross term absent. h=(T−K)/2 per mode before inverse volume. Independent exact PASS9. No whole h_E, transverse colors, actual delayed scheme.
