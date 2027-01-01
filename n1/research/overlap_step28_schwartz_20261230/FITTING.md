# Exact matching of a finite paired density ratio

[Direct measurement](DIRECT.md) · [One-step finite-amplitude estimate](FINITE.md) · [Verification](VERIFY.md)

Define the reading at **nonzero** amplitude by
\[
 F_p(\beta)=-\frac{\log R_p(\beta,N,t)}{t^2B_N},
\]
where \(R_p\) is the product of the two wave densities divided by the
squared vacuum density, and \(B_N\) is the classical Schur cost.
The gauge and signed channels have \(b_g=0,\ b_s=2/(3\pi^2)\).
Both densities and all three values entering each ratio are those of
the [original one-step observable](DIRECT.md).

## Existence, bracket, and a canonical choice

[`calibration`](ChargeLimit/FitWindow.lean) constructs one admissible
cutoff and \(C,\delta,B,K,M>0\). Fix any \(N\ge4\), \(i\ne j\) and
\(0<|t|N^2\le\delta\). Write
\[
 a=C\log N,\qquad m=B_N(t)/B_N,\qquad
 z=b_p\log N,\qquad d=B+K(|t|N^3)^2.
\]
The finite classical cost \(B_N(t)\) is used only in the bounds.
Throughout \(\beta\ge a\) the readings are continuous, the densities
are positive, and
\[
 m\ge\tfrac12,\qquad |m-1|\le M(|t|N)^2,\qquad
 |F_p(\beta)-(\beta m+z)|\le d.
\]
For **every** \(q\ge am+z+d\), the equation
\[
 R_p(\beta,N,t)=\exp(-q t^2 B_N)
\]
has a solution in \([a,\infty)\). All solutions in that band lie in
\[
 [(q-z-d)/m,\ (q-z+d)/m]
\]
and satisfy
\[
 |\beta-(q-z)|\le 2\bigl(d+|q-z| M (|t|N)^2\bigr).
\]
The least solution is strictly increasing as a function of \(q\) on
the indicated half-line. This statement allows other solutions and
does not assume monotonicity of the original density ratio.

* [Temperature continuity](ChargeLimit/FitTemperature.lean) follows
  by integrating the original jointly continuous integrand against
  the compact free Haar law. [`Channel.adjust`](ChargeLimit/FitObserved.lean)
  separates the exact multiplicative classical correction.
* [The uniform comparison](ChargeLimit/FitAffine.lean) uses
  [the lower bound on the multiplier](ChargeLimit/FitSlope.lean).
  The dependence on \(\beta\) in the main term matters because
  \([a,\infty)\) has no finite upper endpoint.
* [Intermediate values](ChargeLimit/FitBracket.lean) give existence.
  Closedness gives a [first crossing](ChargeLimit/FitLeast.lean).
  Applying the intermediate value theorem between \(a\) and the
  first crossing of a higher target proves strict increase of the
  selected solution. See [`Calibration.exact_fit`](ChargeLimit/FitExact.lean)
  and [`Calibration.fit_error`](ChargeLimit/FitBound.lean).

## Same bare parameter and asymptotic identification

Let \(\Delta=-\log R_f/(t^2 B_N)\), where \(R_f\) uses just the real
gluino integral. [`Calibration.shift`](ChargeLimit/FitShift.lean)
gives \(R_f>0\), \(|\Delta-b_s\log N|\le2d\) and the **same set of
bare parameters** for the signed target \(q\) as for the gauge target
\(q-\Delta\). This is an exact consequence of the
[Pfaffian factorization](ChargeLimit/FitMatter.lean).

Suppose now that \(N\to\infty,\ t\ne0\) eventually,
\(t^2 N^6=o(\log N)\) and \(q_N/\log N\to Q>C+b_p\).
[`Calibration.fit_limit`](ChargeLimit/FitLimit.lean) gives eventual
solvability and, for every choice of solutions in the band,
\[
 \frac{\beta_N}{\log N}\longrightarrow Q-b_p.
\]
[`inverse_limit`](ChargeLimit/FitResponse.lean) also gives the
converse correspondence between the slopes of the bare and observed
parameters along any sequence in the band.

For a gauge target specified through constant order, the
[signed prediction](PREDICTION.md) determines the corresponding
constant term for every solution in the band.

This matches one finite observable. It supplies neither the iteration
of a blocked action nor the short-distance two-point and Ward
estimates required by the article target. The sufficient threshold
\(C\) is existential.
