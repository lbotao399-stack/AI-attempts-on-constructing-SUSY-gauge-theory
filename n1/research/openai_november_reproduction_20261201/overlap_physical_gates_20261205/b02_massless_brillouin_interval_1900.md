# B02: interval-certified massless Brillouin Hessian of a five-slot Cartan pulse

Original free massless Wilson-overlap, convention \(D=(I+X/h)/2\), all spatial modes, original AP time before \(N\to\infty\). Use integer pulse v=(-2,5,-1,-1,-1) on times 1,…,5 and true reflected times −2,…,−6. The continuum five-angle Hessian per spatial site is
\[
 {\cal J}=(2\pi)^{-5}\int_{[-\pi,\pi]^5} K(k,p,q)\,\Re\!\{e^{i(q-p)}[\sum_{j=1}^5 v_j e^{ij(q-p)}]^2\}\,dk\,dp\,dq .
\]
K is real on the real torus and is the actual mixed Sylvester kernel in the N32 audit. Its holomorphic continuation uses daggers with the \(i\)-sign flipped in the trig formulas, and uses the phase's even continuation \([G(\delta)+G(-\delta)]/2\) rather than Re at complex angles. The factorized polynomial is \(G(\delta)=\zeta^3(-2+5\zeta-\zeta^2-\zeta^3-\zeta^4)^2\), \(\zeta=e^{i\delta}\).

## Duffy resolution and analytic symbols
K·Re G is invariant under each spatial sign, under simultaneous time p,q sign, and under p,q exchange; it is symmetric in spatial axes 2/3 (axis 1 is the chosen link pulse). Restrict to \(k_i\ge0, 0\le |q|\le p\), retaining both q signs and overall factor \(32/(2\pi)^5\). Five sectors (with multiplicity 1,2,1,2,1) are:
* S1/S2: largest spatial angle t in axis 1 or axis 2; other spatial angles t a,t b; p=t c, q=±t c d, Jacobian \(t^4 c\).
* T1/T2: p=t, second-largest \(a_q=t s\) is spatial axis 1 or 2; other spatial angles \(a_q b,a_q c\), q=±\(a_q d\); Jacobian \(t^4s^3\).
* TQ: p=t, |q|=\(a_q=t s\), spatial angles \(a_q b,a_q c,a_q d\), same Jacobian.
All ratios are in [0,1]; split t into panels [0,π/2],[π/2,π], and split s in T into [0,1/2],[1/2,1]. For S \(a_p=a_q=t\); for T \(a_p=t,a_q=ts\). Each 4-vector of angles in W has all components \(a b_\mu\), one real-box ratio exactly ±1. Define \(\sigma_\mu=b_\mu\operatorname{sinc}(a b_\mu)\), \(R=\sum \sigma_\mu^2\), and evaluate the scaled inverse via the exact identity
\[
 aW=\tfrac12\left[aI-i\gamma\cdot\sigma\,\frac{h-c+a^2}{R+h+c}\right].
\]
It removes both soft axes without adding a real doubler singularity. Use \(\widetilde K=a_pa_q K\); its Jacobian multiplier is \(t^2 c\) or \(t^2s^2\). The scaled W denominator has real lower bound one, independently of numerics: \(h+c\ge1-\cos a\) as \(h\ge1\), \(c=\sum(1-\cos\theta)-1\ge-\cos a\). For \(a\ge\pi/2\) this is ≥1; for \(a\le\pi/2\), \(R\ge(\sin a/a)^2\ge1-a^2/3\), while \(1-\cos a\ge a^2/3\) there. Hence all origin axes are analytically removable in these sector variables.

## Outward Bernstein-domain certificate
Direct interval ball check validates each *separate* variable Bernstein ellipse parameter \(9/5\), all four other quadrature variables real. The code uses the identity \(h^2=1+2\sum_{\mu<\nu}(1-\cos\theta_\mu)(1-\cos\theta_\nu)\). The unified domains (symmetrizing components of an individual symbol) are: common complex scale in low panel; common complex scale in high panel and all its real scalings (cover by \(0\le\Re(a/\pi)\le(1.5+A)/2,\ |\Im(a/\pi)|\le \min(B/2,0.23\Re(a/\pi))\), \(A=(\lambda+\lambda^{-1})/4,\ B=(\lambda-\lambda^{-1})/4\)); one complex ratio with real scale; and all three affected ratios one common complex half-panel parameter times independent real multipliers (low/high). Low panel and its real scalings are inside its one enclosing ellipse by convexity and inclusion of origin. The high wedge follows from the maximal slope tangent to the ellipse at center 3/4: slope \((B/2)/\sqrt{(3/4)^2-(A/2)^2}<0.23\). This covers every variable impact in all five sectors, including when T-family s affects both a complex-scale q symbol and a real-scale p symbol with three complex ratios. The geometry is closed under complex conjugation, so only positive Im is checked.

The ball implementation evaluates cos/sinc centers by 22-term Taylor recurrences. On \(|u|\le4.2\), the omitted analytic coefficient tail is below \(10^{-24}\); sum of absolute terms is <35, and <180 separately-rounded basic operations with binary64 unit roundoff give center error <\(10^{-12}\). The implementation outward-inflates each computed ball by \(3\cdot10^{-12}(1+|\Re z|+|\Im z|+r)\), exceeding all elementary additions/products, magnitude evaluation errors and these Taylor center bounds. For centers possibly up to 4.3 the same estimate remains below \(10^{-12}\) or safely inside the additional direct \(3\cdot10^{-12}\) trig allowance. Trig radius bounds are derivative integrals \(|\cos'(z)|\le\cosh|\Im z|\), \(|\operatorname{sinc}'(z)|\le\cosh|\Im z|/2\). To avoid trusting host sinh/cos, use \(\cosh(y)\le (1-y^2/2)^{-1}\) for \(y<1.1\), otherwise \(3^{\lceil y\rceil}\); the rounding inflation covers arithmetic in these constants. For square roots, first require the h² ball to avoid the negative real branch cut, then disk derivative is bounded by \(1/(2\sqrt{|h_c^2|-r})\) along the ball; stable real/imaginary formulas for square-root centers and the explicit extra \(6\cdot10^{-11}\) radius cover elementary rounding. Interval domain rejection uses outward allowance. Every checked leaf proves simultaneously \(\Re h>1/4,\ \Re(R+h+c)>1/2\). The maxima over leaf bounds give \(\|aW\|,\|(aW)^\sharp\|<17\) and \(\|X\|,\|X^\sharp\|<17\), using \(\|\gamma\cdot\sigma\|\le\sum|\sigma_\mu|\).

| Family | total boxes | verified leaves | outside | max depth | W upper (rounded above) | X upper (rounded above) |
|---|---:|---:|---:|---:|---:|---:|
| common low | 43945 | 21216 | 757 | 25 | 15.286 | 10.570 |
| common high wedge | 65423 | 29171 | 3541 | 22 | 11.724 | 15.249 |
| single complex ratio | 186305 | 85996 | 7157 | 34 | 16.515 | 15.518 |
| three common low | 2236121 | 1009585 | 108476 | 35 | 9.715 | 10.286 |
| three common high | 1097223 | 532236 | 16376 | 28 | 16.501 | 16.123 |

Analytic norm bound for scaled K: set W*=17, h*=1/4, \(a_*=3.5\), \(E_*=4\), \(Y_*=17E_*/h_*=272\). Use the exact identity \(W_p X_p=h_p W_p^\sharp\). For the Z1 terms
\[
 |\widetilde Z_1(p,q)+\widetilde Z_1(q,p)|
 \le 8a_*W_*(E_*Y_*+\tfrac32Y_*^2)/h_*^2,\qquad
 |\widetilde Z_2|\le4W_*^2(E_*+Y_*)^2/h_*^2 .
\]
Thus \(|\widetilde K|\le 2,262,430,720\). The Jacobian multiplier has modulus <14 on every single ellipse. With \(y=\pi(\lambda-\lambda^{-1})/4<0.978\), the maximum |Im(q−p)| for the S directions (t,a,b,c,d) is (y,0,0,2y,y); T1/T2 is (y,y/2,0,0,y), TQ is (y,y/2,0,0,0). Phase factor is ≤\(100e^{11|\Im(q-p)|}\).

Normalized n-point Gauss integration error for one variable bounded by M on its ellipse is ≤\(4M\lambda^{-2n}/(1-\lambda^{-1})\): truncate its Chebyshev expansion at degree 2n−1, exact for the quadrature, and use positivity/total weight 1 in both measures. Telescope five directions separately; the other four use only real averages. Grid orders S=(44,34,34,56,46), T1/T2=(44,44,34,34,46), TQ=(44,44,34,34,34). Summing the half-panel volume factors, multiplicities and q signs bounds total analytic quadrature error by \(4.60\times10^{-5}\) (e.g. raw per-coordinate contributions rounded up \(4.58e-5,1.25e-4,1.60e-6,4.36e-6,2.12e-7\) for (44,y),(34,0),(56,2y),(46,y),(44,y/2), then with total panel factor \(32(\pi/2)/(2\pi)^5\)).

## Outward finite-grid error
Gauss inputs are verified independently against exact binary ratios. 100-decimal outward Legendre recurrence brackets each exact root by opposite signs at computed center ±10^-65 (all N roots distinct); derivative and normalized weight evaluated in this tiny interval by Legendre recurrence. Across n=34,44,46,56 the largest absolute normalized abscissa error is \(8.28e-17\), largest relative weight error \(4.28e-13\).

The real tensor C evaluator uses 20-term Taylor sinc/cos for all angular table inputs and x87 long double accumulation; no external trig library is required. Put \(\epsilon=2^{-47}\) as an enlarged local rounding/input unit. For real angles ≤π, Taylor coefficient absolute sums ≤\(\sinh(\pi)/\pi<3.68\) and \(\cosh\pi<11.60\); an 80u bound of recurrence summation/multiplication (u=binary64 unit roundoff), exact input node error and argument multiplication bound imply sinc error ≤5ε and cos ≤16ε. Each \(\sin \theta/a\) uses the same approximate scale which generated its angle \(\theta=a b\) in the code (shared t, or shared t*s), so errors are proportional to scale, not proportional to \(1/a\). Scaled sine vector error is ≤20ε, c error ≤64ε, \(|h-\hat h|\le160\epsilon\) from its Euclidean norm formula, E error ≤60ε; y/x quaternion components or trace formulas give Y error ≤2000ε.

For real data \(\|aW\|\le9\): at a≤π/2 use \(h-c\le8,\ h\le7,\ |\sin a|\ge2a/\pi\); at a≥π/2 use c≥0. Then \(\|Y\|,\|E\|\le1,\ \|Z_{p,\mathrm{scaled}}\|\le18\). The alternative formula has exact \(R+h+c\ge1\) (proved above), perturbation ≤310ε. Its vector quotient error is ≤\(10^4\epsilon\) including numerator errors \((24\cdot20+2(160+64+10))\epsilon\) and true quotient norm ≤18. The leg \(Z_{p,\mathrm{scaled}}=(aW_pE-(aW_p)^\sharp Y)/h_q\) has error ≤\(10^5\epsilon\); the scaled Z2 trace error ≤\(1.45\cdot10^7\epsilon\). Both linear Z1 order errors use \(a≤\pi,\ h≥1\), trace factor 4, and the exact \(W X=hW^\sharp\); in scalar quaternion formula \(Y Y^\sharp\) is its scalar square. Together their error is <\(1.4\cdot10^6\epsilon\). Using \(2\cdot10^7\epsilon\) for total \(\widetilde K\) allows basic operation rounding and chirality summation. Exact \(|\widetilde K|\le1900\) from the same formula with real constants \(a\le\pi,W\le9,h\ge1,E,Y\le1\). Horner pulse factor error ≤\(4\cdot10^4\epsilon\): unit phase combined from table sin/cos has error ≤60ε, coefficient polynomial absolute derivative ≤14 and modulus ≤10 on circle (allow neighborhood rounding). Exact |G|≤100 and Jacobian multiplier ≤10; its error ≤100ε. Summing these absolute bounds over normalized total domain volume \(32\pi(2)(7)/(2\pi)^5<0.144\) gives <\(2.2\cdot10^{-5}\) for value propagation. Per-node weight relative errors (<\(5(4.28e-13)\) plus basic multiplications) and longdouble sums (≤132m terms per box, unit≤2^-64) cost <\(10^{-8}\) using computed absolute contribution sum <4.2 and the foregoing error bound. Use final finite-grid error ≤\(2.5\times10^{-5}\).

Supporting replay code and all weights tests are in [replay source](b02_massless_brillouin_interval_replay_1900.md). The pressure transfer, bounded pulse derivatives, and exact physical scope are in [massless pressure theorem](b02_massless_native_seam_pressure_1900.md).

## Final interval and native consequence

The replay completed all 32 subpanels, final normalized value \(-8.78514193\times10^{-5}\), absolute normalized contribution sum \(4.09210455\). The conservative total enclosure is
\[
 {\cal J}\in(-1.589\times10^{-4},-1.685\times10^{-5}).
\]
Combining with the pinned massless pressure theorem yields a strict physical Haar-integrated gauge reflection negative square at m=0 and physical β=4log N on every sufficiently large admissible even isotropic cutoff. In detail the massless AP center-pinned Hessian converges uniformly to \({\cal J}\); uniform normalized third pulse derivatives from the two-ended determinant produce a fixed small amplitude square whose mixed finite log contrast is ≤−c s² per spatial area. Choose the irreducible boundary B sufficiently small *after* s using the uniform O(|B−I|) pressure perturbation, then choose N large enough for the physical Haar seam pressure error to be <c s²/4. Kernel symmetry means the corresponding 2×2 real-positive-entry matrix has negative determinant; small Haar bumps near the two half-backgrounds then give the strict reflected negative square. Gauge average the bumps if gauge-invariance is required. This is massless and keeps the actual AP sign, both seams, Wilson/collar, full Haar and full Pf. It does not bound the size of the resulting negative expectation after physical normalization as N→∞, does not by itself refute regeneration of RP for a restricted renormalized continuum class, and does not itself authorize any ledger update.

Relative sign strengthening: because the physical log cross contrast remains ≤−cN³, the cross-to-geometric-diagonal ratio of the true half kernel grows exponentially in area. Choose disjoint small half bumps about the two backgrounds, so continuity preserves this ratio up to a fixed factor; choose their scalar amplitudes to equalize their own reflected diagonal terms. If F is the difference of these (absolute value their sum), then
\[
 \frac{\langle \Theta F\,F\rangle}{\langle \Theta |F|\,|F|\rangle}
 =\frac{1-r_N}{1+r_N}\longrightarrow -1,\quad r_N\ge e^{c'N^3}.
\]
Bumps can be gauge averaged within disjoint compact orbit neighborhoods (the differing pulse plaquette conjugacy classes distinguish the two gauge orbits). Sup normalization does not change this ratio. It is original-law normalization by the absolute *reflection pair* of those chosen bumps only; the denominator may be tiny and is not the physical L² norm or a renormalized observable lower bound.
