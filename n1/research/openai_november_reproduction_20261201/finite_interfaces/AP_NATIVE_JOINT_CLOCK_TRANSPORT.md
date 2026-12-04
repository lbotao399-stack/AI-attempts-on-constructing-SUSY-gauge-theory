# Joint native AP clock transport: exact spectral hypothesis test

Keep the same native Hermitian odd source and separated reference clock on two genuinely matched endpoints (for example two masses on one physical \(N\)-history). The two ensembles retain their **own** actual positive AP transfer, complete source/cofactor, oriented vacuum and physical reference amplitude. If earlier/later masses are estimated on paired paths, those paths must already give honest original weighted means for both endpoints. This test cannot turn a fixed gauge archive or approximate endpoint likelihood into genuine ensemble data.

Fix common physical \(T\), clock grid \(\Delta=T/M\) and reference integer \(r_0\) as in AP_NATIVE_COMPACT_CLOCK_BAND_INFERENCE. For scalar clock \(r\) let
\[
 K=M-2r_0,\quad k=r-r_0,\quad
 R_r(x)=\frac{x^k+x^{K-k}}{1+x^K},\quad
 m_r^\pm=\frac{G_r^\pm}{G_{r_0}^\pm},\qquad x=e^{-\Delta\omega}\in[0,1].
\]
Both original thermal arcs enter, and \(x=0\) represents possible escaped frequency only in the compact relaxation. Each endpoint has a normalized reference spectral measure, and \(m_r^\pm\) are its real \(R_r\) moments. Paired gauge histories are **not** by themselves paired spectral states.

## Sharp amount any compatible compact spectral coupling must move

For \(0\le d\le1\), among all probabilities on \([0,1]^2\) with the specified left/right \(R_r\) moments, minimize mass of the event \(|x-y|>d\). This allows *any* positive compact endpoint measures matching the finite data, so a positive lower bound rejects every candidate endpoint pair that can be matched within \(d\) in this spectral coordinate. It does not prove dynamics, a mass-history correspondence, or physical energy motion without converting the compact coordinate. On a fixed compact positive band, the map to energy is invertible; constraints on physical energy movement can instead be implemented on the appropriate compact allowed set, with explicit treatment of \(x=0\).

This is a well-defined compact linear optimization: split into two **tagged** compact copies \(C_0=\{|x-y|\le d\}\) and \(C_1=\{|x-y|\ge d\}\), assigning objective cost 0 or 1. A boundary mass can be moved to \(C_0\), so the infimum is attained and is for the strict event \(|x-y|>d\). With \(p\) nontrivial clocks per endpoint, an optimal certifying coupling can be chosen with at most \(2p+2\) atoms on the tagged space: use the convex hull of the \(2p\) clock coordinates and the objective coordinate and apply Carathéodory. This is a finite representation theorem, not a claim that optimizing a discrete trial grid supplies the continuous minimum.

A rational dual test \(F(x,y)=\sum_r c_r R_r(x)+\sum_r e_r R_r(y)\) is valid when \(F\le0\) on \(C_0\) and \(F\le1\) on \(C_1\); then the same native linear combination of \(m_r^\pm\) lower bounds moved mass. Constants are allowed via either reference \(R_{r_0}=1\). These tests attain the sharp value as a supremum: any smaller objective paired with the exact specified moments lies outside the compact convex hull, and strict separation from that hull gives a dual with a nonzero objective coefficient of the right sign (compare to a feasible point with identical moments). The dual coefficients can be rationally rounded with slack by a small downward constant shift. Numerical solutions are only candidate duals. Validate the inequalities on the **full tagged domains**, e.g. after clearing the positive denominator \((1+x^K)(1+y^K)\), not just on sample points. A fixed certifying direction can be tested on the original simultaneous paired uncertainty region; measurement intervals may weaken, but cannot invalidate, a genuinely outward lower certificate.

## A cheap exact dual with an original two-history gauge estimator

For a clock at \(k\ge1\), \(R_r\) is nondecreasing in \(x\), and \(0\le R_r'(x)\le K\) on \([0,1]\): the lower statement follows from the thermal cosh ratio, and the upper follows by dropping the subtracted denominator derivative and bounding the polynomial numerator derivative by \(k+(K-k)\). Also \(0\le R_r\le1\). Put \(D=|m_r^+-m_r^-|\). Every compatible coupling obeys
\[
 W_1(\lambda^-,\lambda^+)\ge D/K,\qquad
 \Pr(|x-y|>d)\ge\max\!\left\{0,\frac{D-Kd}{1-Kd}\right\}\quad(Kd<1).
\]
For the latter the rational test \(F=(\pm[R_r(y)-R_r(x)]-Kd)/(1-Kd)\) is itself a dual certificate, using the measured sign (or a simultaneous region if selecting after measurements). If both ensembles have separately shown finite-band persistence, this extra test can still exclude a small-motion correspondence. Conversely it is not justified to assume a correspondence merely because both ensembles have positive Gram data or the mass difference is small.

The signed comparison needed to show \(\sum c_rm_r^-+\sum e_rm_r^+>\tau\) avoids noisy divisions. Let \(U_r^\pm\) be the two original undivided weighted means with positive \(U_{r_0}^\pm\). Test the original bilinear contrast
\[
 U_{r_0}^+\sum_rc_rU_r^-+
 U_{r_0}^-\sum_re_rU_r^+
 -\tau U_{r_0}^-U_{r_0}^+>0 .
\]
It can use the **same** path estimator for each mass pair and their full joint covariance, but the product of means must use independent path slots, e.g. the symmetric direct two-history U-statistic with no self-pairs. Otherwise same-path gauge correlation adds a bias and can create a false transport witness. The result places no lower bound on the physical signed-source amplitude across endpoints; that separate comparison uses the actual positive reference readings and vacua.

## Checks and scope

For the already directed original balanced odd source on the fixed-flat \(N=36\) benchmark at \(m=\pm1/2592\), choose \(M=12,r_0=1,r=2\) (clocks 3 and 6). The imported outward intervals give \(m_2^- - m_2^+>2.73\times10^{-8}\) on these actual fixed fields. Hence their normalized spectra cannot agree exactly, and their compact Wasserstein distance is \(>2.73\times10^{-9}\); the effect is tiny and not an interacting comparison. A separate rational positive AP example places both endpoint spectra in the same dynamic band \((1/4,9/10)\), yet atoms at \(9/20\) and \(17/20\) give a midpoint clock difference \(>0.704\). The simple dual forces more than \(0.408\) probability to move by \(>1/20\), irrespective of alternative compact endpoint spectra matching those clocks. For the true near-pole mass history, both original positive weighted reference clock data and a comparison tolerance appropriate to the physical band are unmeasured. The test does not assume the free exponent, resolve a true renormalization step, or increase the score.
