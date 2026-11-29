# W4 exact three-axis degree-five obstruction to range two

Native source: n1/research/cliff40_20261126/05/covariant_dirac_reference.md, commit prefix 7149adc7, Git blob c045b3de441d0ef35dae4a8c07339cdd7f517cb5, equations (4), (8), (12)–(13). Consider its actual massless z=1 W4 reference, not a Wilson replacement or a W5 claim. This is a finite-range matching obstruction at flat links; it is not an obstruction to locality with tails or a claim about the complete normalized C14 output.

Write P=Σ_i p_i², S4=Σ_i p_i⁴, and W=Σ_n w_n(p)(p+2πn)/|p+2πn|², so D^−1=1/2−iγ·W and vector part of D is B=W/(1/4+|W|²). Its n=0 contribution is (p/P)(1−P/12+f4+O(|p|⁶)), where f4=S4/360+Σ_{i<k} p_i²p_k²/144.

One-active-axis aliases give the leading analytic correction A. Write r=2πm, m>0. For alias ±r e_i, the component i cubic contribution after pairing is −6 p_i³/r⁴, and a transverse component j is 2 p_i² p_j/r⁴. This is obtained by expanding the exact w_n denominator and the Dirac inverse together; the two transverse zero-axis sinc factors change only at higher order. Summing m≥1 uses Σ r^−4=1/1440. An alias with two or more nonzero axes begins at degree at least four, and pairing n,−n cancels its even degree because W is odd. These Taylor expansions are locally uniformly summable off n=0: the nonzero alias denominators stay bounded from zero near p=0, and products ∏_{i:n_i≠0} |n_i|^−2 bound the weights (and their finitely many Taylor coefficients) with a summable majorant; the inverse vector and its fixed derivatives are uniformly bounded there. It follows that
```
A_j = p_j(P−4 p_j²)/720,
W = p(1−P/12+f4+O(|p|⁶))/P + A + O(|p|⁵).
```
Rational expansion of B now gives
```
B_j = p_j − p_j P/6
      + p_j[P²/144 − f4 − 2 p·A] + P A_j + O(|p|⁷).
```
For distinct j,k,l, [p_j p_k² p_l²] B_j = 1/240. Also [p_j⁵]=1/120, [p_j³p_k²]=−1/720 and [p_jp_k⁴]=1/72. The axis value is consistent with the exact 1D identity: 4 sin²(p/2) Σ(p+2πn)^−3=(1/2)cot(p/2), giving D=1−cos p+iγ_j sin p on every one-axis slice. The new obstruction is a genuine coupling of three axes.

Any translation-invariant stencil with ℓ1 displacement ≤2 has Fourier modes supporting at most two axes. Hence it has zero third-axis mixed derivative regardless of coefficients or spin/color admixture. This remains an **exact finite AP obstruction for sufficiently large equal periods N**, not relying on observing p0=0. Let j=0 be temporal, k,l spatial, t=π/N. Apply the product of odd centered evaluation at temporal ±t, each spatial even centered difference at ±2t relative to 0, and the exact iγ_0 coefficient projection. Each stencil term is killed because it lacks at least one axis. The W4 functional is t^5/15+O(t^7), with all its evaluation points legal AP/periodic momenta, and therefore nonzero at every sufficiently large finite N. For a deliberately conservative explicit sufficient N, apply the source Eq.(7) strip norm to this composed one-variable functional on complex |t|≤R=2^-26. The largest coordinate magnitude is 2R, within the strip; the product difference has coefficient ℓ1 norm at most 4 and normalized Clifford trace has norm at most 1. Thus |F|≤12, F is odd, and the remainder after t^5 is at most 12(|t|/R)^7/[1−(|t|/R)^2] by Cauchy. For 0<t≤2^-96 this is smaller than t^5/15, so N≥2^98 suffices using π<4. This huge number is only a rigorous sufficient threshold, not a prediction of the first failing N. A genuinely new displacement touching three axes is necessary for equality on all such periods; using arbitrary extra coefficients on range two cannot repair it. This cannot rule out a lower-order (e.g. O(p³) error) match, a specified error tolerance, or an isolated finite N below that sufficient threshold. Even a correct range-three response is not proof of complete W4/W5 matching, native C14 closure, or scale propagation.

Replay: python3 -B -S check.py. Exact rational symbol expansion and stencil support tests only.
