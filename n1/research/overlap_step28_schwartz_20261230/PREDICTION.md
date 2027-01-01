# The signed reading after fitting one gauge observable

[Exact matching](FITTING.md) · [Massless finite part](APFINITE.md) · [Verification](VERIFY.md)

Use the actual paired Haar density ratios \(R_g,R_s\) with their
shared cutoff, transverse direction \(i\ne j\), Schur cost \(B_N\),
and \(F_p=-\log R_p/(t^2B_N)\). Suppose \(N\to\infty\),
\(t\ne0\) eventually and \(|t|N^3\to0\). For each fixed admissible
cutoff and **any** positive bare parameters \(\beta_N\), the ratios
are eventually positive and
\[
  F_s(\beta_N)-F_g(\beta_N)
       =\frac{2}{3\pi^2}\log N+f_{ij}+o(1).
\]
The constant is exactly the [two-integral formula](APFINITE.md).

[`amplitude`](ChargeLimit/FSAmplitude.lean) first uses the fourth-order
estimate at nonzero amplitude in Wilson units. The signed and gauge
logarithms have a common classical term. [`difference`](ChargeLimit/FSReadout.lean)
cancels it exactly, including its finite-amplitude error.
[`exact_cost`](ChargeLimit/FSSchur.lean) uses the
\(O(N^{-2})\) relative correction to the free denominator.
[`density_gap`](ChargeLimit/FSShift.lean) is the result for the two raw
positive ratios. Their difference in log units equals the translation
\(\Delta_N=-\log R_f/(t^2 B_N)\) of [the exact matching theorem](FITTING.md).
For independently chosen such amplitudes at \(M,N\) with \(M/N\to a>0\),
`translation_step` gives \(\Delta_M-\Delta_N\to2\log a/(3\pi^2)\).

## A prediction using only the gauge fit

Choose the cutoff and band \(\beta\ge C\log N\) furnished by
[`calibration`](ChargeLimit/FitWindow.lean). Let \(Q>C\) and prescribe
a gauge target \(q_N=Q\log N+R+o(1)\). For all sufficiently large
periods a least solution exists for \(R_g=\exp(-q_Nt^2B_N)\) in
this band. [`joint`](ChargeLimit/FSFit.lean) proves that the signed
target \(q_N+\Delta_N\) has exactly the same solution set.
[`prediction`](ChargeLimit/FSPrediction.lean) proves, for **every**
choice of such gauge solutions,
\[
 \frac{\beta_N}{\log N}\to Q,\qquad
 F_s(\beta_N)=\left(Q+\frac{2}{3\pi^2}\right)\log N+R+f_{ij}+o(1).
\]
No constant term in \(\beta_N\) is needed. The bare parameters are
fitted independently at each volume. Propagation of a full action
between successive blockings is a separate problem.
