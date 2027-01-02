# Exact sole soft SU(2) noise: quadratic complex loss and scaled score derivatives

Main 45ce40323324dbb3897467e97e394b13cbe824d3. Original Components §2, actual packet146 thin complex selected Gaussian/noise scalar, actual strict block noise kernel normalization and actual first physical raw outer law. The first hard2 gauge part is deterministic: this calculation applies to the one original soft bond normalizer/density, first or ordinary, not a second hard noise law. It sharpens the complex normalizer comparison without asymptotic Bessel expansion, and improves the actual retained conditional history Fisher bound at positive large coupling. No all-role integrated complex estimate or T05 score follows from this local factor alone.

## 1. Actual probability Haar radial distribution and positive moments

Let s(u)=1-Tr(u)/2 in [0,2]. Writing SU(2) as unit quaternions with q0=cos theta, normalized Haar gives theta density (2/pi) sin²(theta) for 0<=theta<=pi. Change s=1-cos theta to get the EXACT price density (2/pi) sqrt(s(2-s)) ds. For a>=1,
```
Z(a)=(2/pi) integral_0^2 exp(-as) sqrt(s(2-s)) ds
     >= (4/(3pi e)) a^-3/2.
```
Restrict to 0<=s<=1/a, where e^-as>=e^-1 and sqrt(2-s)>=1. For every integer k>=0,
```
(2/pi) integral_0^2 s^k exp(-as) sqrt(s(2-s)) ds
   <= (2sqrt(2)/pi) Gamma(k+3/2) a^(-k-3/2).
```
Therefore E_a[s^k] <= C_k/a^k with C_k=(3e sqrt(2)/2)Gamma(k+3/2). In particular use C_1=16 and C_2=48 as convenient larger universal constants (these replace the smaller explicit values for k=1,2). The variance is <=48/a² and also <=1. This is a uniform estimate of the true one-bond price distribution, independent of the physical held predictor q, by the original SU(2) right Haar translation.

## 2. Exact complex modulus, zero-free disk, and derivative bounds

For z=a+ib, let p_z(u|q)=exp(-z s(u q^-1))/Z(z). Normalize on the common REAL Haar contour. Put mu=E_a s. The characteristic function identity gives
```
 |Z(a+ib)|/Z(a)=|E_a exp(-ib(s-mu))|
 >= Re E_a exp(-ib(s-mu))
 >= 1 - b² Var_a(s)/2 >= 1-24 (b/a)².
```
The middle inequality uses cos x>=1-x²/2 pointwise. For |b|/a<=1/10, the final lower is at least 1/2, so the true Z(z) is nonzero and
```
 |p_z(u|q)| = (Z(a)/|Z(z)|) p_a(u|q)
             <= exp[48 (b/a)²] p_a(u|q).
```
The quadratic loss is exact up to this explicit constant and contains NO independent O(1/a) or O(|b|/a) term per actual bond. The absolute normalized marginal on any selected product of m true conditional soft bonds thus costs exp[48 m(b/a)²] on the same real q/conditional variables. The normalized full global scalar Z is extracted only once per actual bond according to original Reset; if a particular local role has already absorbed its scalar normalization, do not insert this density or price again.

The actual thin complex inverse coupling beta has z=kappa beta for the original fixed positive noise stiffness kappa. The sector a>=1, |b|<=a/10 is simply connected and zero-free, so log Z is defined by its real value on the positive axis. Differentiation on the fixed compact Haar contour gives
```
 |Z^{(k)}(z)/Z(z)| <= 2 C_k a^-k.
```
Every kth logarithmic derivative for k>=1 is a finite polynomial in these ratios with derivative degree k, so |(log Z)^(k)|<=C'_k a^-k. Also |log|Z(z)||<=C+(3/2)log a using both radial bounds. These are literal scalar extraction/score derivatives, in beta units the factor kappa^k cancels a^{-k}: <=C'_k (Re beta)^-k. For the branch imaginary part no extra multiple of 2pi occurs; along a+itb integrate the derivative bound, yielding |log Z(z)-log Z(a)|<=C_1' |b|/a. Thus actual global scalar fee, including its complex phase, has the original O(1+log y) per-bond magnitude bound.

On held q, for k>=1 the beta derivatives of the normalized p_{kappa beta} are p times the finite complete derivative polynomial of -kappa s-log Z(kappa beta). The actual E_a s^j bound above and fixed logarithmic derivative bounds give
```
 integral |partial_beta^k p_{kappa beta}(u|q)| du
 <= C''_k (Re beta)^-k exp[48 (Im beta/Re beta)²].
```
There is no derivative of a hard Borel guard or of a q that is held fixed in the beta trial. On moving actual physical coordinates the q/U velocities and actual affine determinant/score remain separate, as in the previously bound real-chart source. For k=0 just use the exact modulus. The proof is local and uniform even when chosen predictor is a rough fallback: no minimizer differentiability is used.

## 3. Same-chart use and actual retained history

In the original thin strip Im beta/Re beta<=C/(1+log y)^30, the true selected Gaussian loss is quadratic in this ratio, and the **true sole soft normalized product** above obeys the same quadratic dependence. If the original complete component read contains at most C_L r^4 m distinct soft bond coordinates (actual support units m), the combined extra absolute cost is exp[C_L r^4 m/(1+log y)^60] = exp[o(1)m], since r=ceil(log y)^2. This is uniformly paid by one original spare component exponent, not a separate full-volume normalization. Keep exact original off-window ratio/owner/rare sources and fixed hard chart; this estimate supplies only the soft normalized factor and fixed-beta derivative/phase, not their other hypotheses. The actual first hard2 raw outer law adds no second noise normalization.

For the real fitted two-history retained comparison proved in ref-retained-history-score, take a_s(t)=kappa beta_{s+1}(t)>=1 and let beta_min,s=min of the two real input couplings. The conditional variance of the actual one-step score is <=48 m_s |delta beta_{s+1}|² / beta_min,s², since kappa factors cancel. Chronological centered score orthogonality still applies; hence the SAME complete retained probability history now obeys
```
 ||P_1-P_0||_1 <= sqrt(48 * sum_{s<j} 4V_s |delta beta_{s+1}/beta_min,s|²).
```
This strengthens the earlier uniform price [0,2] bound without assuming any interacting gauge covariance decay. It controls arbitrary joint bounded Borel observations and all actual tag choices on their own normalized conditional probability law; no positivity of an interacting fermion marginal or derivative of the later Borel observation is used. The exact full-wave product and normalized physical density comparison still require their actual separate fitted coefficients and physical denominator.
