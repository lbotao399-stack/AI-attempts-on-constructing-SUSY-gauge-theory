# N=42 original fixed-bare Ward root: constructive log-coupling response decay

**Scope.** Fixed period N=42 and the original compact Wilson–Majorana full-probe Ward equation, not an actual terminal-coordinate trajectory. The result uses the staged explicit fixed-bare mass-slope certificate and the actual-chart/Haar/source/complement bounds; it supplies a bare derivative that decays with g rather than a scale-independent mark estimate. Pins: [original Wilson compact leading model, PR81/43e9be57](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_compact_ward_root/README.md#L42-L128), [original Wilson/source conventions, PR158/9e1e1902](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9e1e1902bcf11ccf742f343225146f2ba6a837b8/n1/research/cliff40_20261126/13/coupled_physical_response.md#L26-L56), and the local proof chain ward_vacuum_measure_matching.md, ward_N42_full_source_symbolic_threshold.md and ward_N42_mass_slope_certificate.md. No mass normalization, regulator or current is changed.

Let \(N=42,V=N^4,n=6V,d=9(V-1),D=d+6=9V-3\), \(g^2=4/\beta,\kappa=\beta/4=g^{-2},b=\log\beta,L=\log(1/g)\); \(m\in[-1/2592,0]\). Let \(K_N,P_0=P_m(1)>0\) be the original matched leading vacuum factors. Use \(R_c=10^{-11},r_*=R_c/4\), and \(0<g\le r_*^2\).

## Extend the actual compact comparison in complex bare coupling

Take a multiplier \(\zeta\) in the closed disk \(|\zeta-1|\le\epsilon,\ \epsilon=1/(100D)\). The gauge integrations are over exactly the original real compact contour, now using \(e^{-\zeta S_W/g^2}\). The finite-lattice compact integral of bounded polynomials is holomorphic in this coupling. Do not analytically continue the normalized physical expectation through an unchecked complex zero. For the six **raw scaled** source integrals use their exact \(\zeta/g^2\) prefactor:

$$
 Z_\zeta=\int P_m(U)e^{-\zeta S_W(U)/g^2}dU,\qquad
 U_{j,\zeta}=\frac{N^{a_j}\zeta}{g^2}
       \int A_j(U,m)e^{-\zeta S_W(U)/g^2}dU .
$$

Here \(a_j=4\) on c and \(5\) on tau,s, and A_j are the original complete signed rows. Work with the same actual central variables \(Y=gy,\ z_\perp=(g/r)v\) based on **real** g, and keep L fixed at the real center. There is no complex change of integration contour. The leading normal model \(E_0\) is positive definite and quadratic in the D normal variables. At each fixed u and color axis:

- The vacuum Gaussian integral with exponent \(\zeta E_0\) is exactly \(\zeta^{-D/2}\) times its \(\zeta=1\) value, using the branch real at 1, valid by analytic continuation in \(\Re\zeta>0\).
- With the order-q parallel commutator removed (as paid in the actual source ledger), the leading two-clover source is a homogeneous quadratic polynomial of v,y contracted with the fixed original free cofactor. Its angular-Gaussian integral therefore scales by \(\zeta^{-D/2-1}\), **before** the raw source prefactor. Multiplication by \(\zeta\) gives precisely the same \(\zeta^{-D/2}\) as for Z. This assertion is valid for all six complete, time-differenced or undifferenced, channels separately.

Thus the physical leading six-channel vector \(a_j(m)\) has **zero** \(\zeta\)-derivative, after dividing by the same holomorphic leading vacuum \(J=K_N P_0 g^D L\,\zeta^{-D/2}\). Using \(\log(1/g)\) fixed in J simply means comparing the leading radial length \(L/2\) to the same actual annulus; no missing complex logarithm is differentiated. Define analytic *raw* errors on the disk \(E_v=Z_\zeta/J-1,\ E_j=U_{j,\zeta}/J-a_j(m)\).

## Explicit absolute ledgers on the coupling disk

The actual determinant, clover and all Gaussian-domain estimates are unchanged except for a real positive tilt. For named-cone actual comparisons use \(\lambda_i=(1-\epsilon)(1-1764R_c)\), and for complete actual charts use \(\lambda_f=(1-\epsilon)(1-8820R_c)\). These are legitimate lower fractions of \(E_0\) for \(\Re\zeta\,S_W/g^2\) on the respective regions. With \(h_i=\lambda_i(4/441)\) (and corresponding \(h_f\)), the exact budgets give:

- \(\lambda_i^{-D/2}<2,\ \lambda_f^{-D/2}<4,\ d/h_i<56000^2,\ d/h_f<4\cdot10^9\); also \(|\zeta|^{D/2}<2\), \((\Re\zeta)^{-D/2}<2\) and \(|\zeta|<2\).
- The same-u **combined** Haar/Pfaffian variation under the actual tilted action has unlogged price <3e−7, replacing the purely real Gaussian ratio 4/3 by 2 in the previous bound. For the action swap \(|e^{-\zeta s}-e^{-\zeta t}|\le|\zeta||s-t|e^{-\Re\zeta\min(s,t)}\); the previous exact polynomial and radial costs, now with \(\lambda_i\) and its Gaussian ratio 2, give <1 for the vacuum swap.
- Vacuum leading-model cutoffs at the longest-row domain and Y tail can be multiplied by four: one tilted Gaussian mass ratio <2 and at most one extra covariance factor \(1/\Re\zeta<2\). Radial length shift costs <56 instead of <28. Actual outer annulus and core still cost <16 and <110 using \(\lambda_f^{-D/2}<4\); the actual inner Y tail is <2e−14 with \(h_f\).
- Their total vacuum cost per central sign in original unlogged units \(J_0P_0 G g^D\) is <200. Sixteen signs divided by J brings factor \(2|\zeta|^{D/2}/L<4/L\).

For the complete source ledger, all retained and omitted chart estimates remain absolute. The only additional factors are \(|\zeta|<2\) in the raw prefactor and at most another \(|\zeta|<2\) in the action swap. The same unlogged radial costs, using the unchanged r/q domains, and same Gaussian mass and covariance caps suffice. In particular the \(10^{45}\) bound for the normal degree-eight moment under full chart domination still holds via \(d/h_f<4\cdot10^9\), and the full \(\lambda_f\) Gaussian mass ratio remains <4. The zero-order and omitted source estimates do not assume sign of \(e^{-\zeta S}\); take its modulus and retain the original Pfaffian or cofactor bounds, valid at real m. The leading-domain cutoff and radial-width terms use real-part tilt for absolute integrations and the extra \(\zeta\) accompanies the source there as well. For any omitted-piece estimate tied to a sharper real moment, use instead the crude absolute bounds from the complex-mass comparison (actual annular source controlled by the same degree-two shape polynomial, the omitted Y piece by degree four, and the actual core by four constant balls and the degree-two transverse moment). They are below 10^52 N^8 189^n with this coupling tilt. Paying a factor ten on the entire previously bounded unlogged per-sign ledger remains conservative (<\(10^{71}N^8 189^n\)); after its factor \(<4/L\) use \(10^{74}N^8 189^n/L\).

For the exterior use the verified full-chart complement constant \(C_{\rm co}\). The vacuum at inverse coupling \(\Re\zeta/g^2\) pays \(C_{\rm co}\,g^D(\Re\zeta)^{-D/2}\) times the bound \(|P|\le9^n\), so after normalizing by J it costs at most \(4\cdot189^n C_{\rm co}/(K_N L)\). The exterior original source has \(|A_j|\le12N^3 S_W\,9^{n-1}\). Absorb its factor \(S_W |\zeta|/g^2\) exactly by halving \(\Re\zeta/g^2\) in the exponential, with cost \((2/e)|\zeta|/\Re\zeta<4\). Applying the exterior bound again and paying \((\Re\zeta)^{-D/2}|\zeta|^{D/2}<4\) gives the stated exterior source constant below. No complex sign or pointwise inverse in this region is assumed.

For explicit conservative constants, write

$$
 C_v^b=1000+4\cdot189^n C_{\rm co}/K_N,\qquad
 C_s^b=10^{74}N^8 189^n+
           200\cdot2^D N^8 189^n C_{\rm co}/K_N .
$$

Then \(|E_v|\le C_v^b/L,\ |E_j|\le C_s^b/L\) on the full relative coupling disk. The bounds refer to the original finite regulator and the same vacuum denominator units, not scale-uniform estimates across different periods.

## Cauchy gives a decaying true bare derivative

At \(\zeta=1\), \(\partial_\zeta=\kappa\,\partial_\kappa=\beta\,\partial_\beta=\partial_b\). Since the normalized leading \(a_j(m)\) is constant in \(\zeta\), Cauchy applied to the **raw** errors gives \(|E_v'|\le C_v^b/(\epsilon L)\), \(|E_j'|\le C_s^b/(\epsilon L)\). At the real center use
\(C_j=(a_j+E_j)/(1+E_v)\) and choose \(L\ge2C_v^b\). By the earlier actual mass-slope certificate, on its named interval \(|C_j|<204\). Therefore

$$
 |\partial_b C_j|
 \le \frac{2(C_s^b+204 C_v^b)}{\epsilon L}
 =: \frac{T}{L}
$$

uniformly over the entire negative-mass sign strip. This is a quantitative gain over a direct action-mark bound, which gives only \(|\partial_b C_j|\le\text{constant}\). It does not imply an extra 1/L without stronger control of a further logarithmic remainder or its derivative: a comparison bounded by O(1/b) on a fixed complex b strip alone still allows a term sin(b)/b with a derivative of that same order.

At the actual fixed-bare root \(m_*(b)\), let \(H(C)=s_2\tau_1-s_1\tau_2\) and \(D_W^{\rm Gram}(C)=c_1\tau_2-c_2\tau_1\), using scaled channels (the superscript distinguishes the latter number from the Wilson operator). \(H=0,\ D_W^{\rm Gram}>7955\), and the earlier real certificate gives \(F_m>4/5\) for \(F=H/(42D_W^{\rm Gram})\). The implicit function theorem and uniqueness give one smooth local root throughout the admitted bare interval. At it the derivative of the denominator cancels from \(F_b\), so

$$
 \left|\frac{d m_*}{db}\right|
 =|F_b/F_m|
 \le\frac54\frac{4\cdot204}{42\cdot7955}\frac{T}{L}
 =\frac{1}{L}\,\frac{(5/2)\,4\cdot204\,(C_s^b+204C_v^b)}
                        {42\cdot7955\,\epsilon}.
$$

Here \(g\) must lie both in the actual fixed-bare mass-slope certificate range and \(g\le \exp(-2 C_v^b)\). The numerical constants are intentionally enormous, while the asymptotic statement is precise: the **actual fixed-N bare log-coupling derivative decays as O(1/log(1/g))** as g decreases to zero. Since this rate alone is not integrable in b at infinity it does not certify total variation of the branch. Value convergence of the isolated real root follows separately from the known uniform channel-value fit and its positive mass slope, not from integrating this bound. No derivative or bracket for terminal beta_0 follows.

Run: python3 -I -B ward_N42_log_coupling_fixture.py

This exact replay checks coupling-disk and Gaussian reserve arithmetic, the common Gaussian scaling cancellation on model homogeneous sources, and the implicit-root bound factor. It does not claim complex zeros of the original signed partition function are absent.
