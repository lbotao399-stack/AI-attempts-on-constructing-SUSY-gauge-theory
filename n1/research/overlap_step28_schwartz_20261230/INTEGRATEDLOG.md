# Reading the fermionic logarithm from integrated densities

[Overlap coefficient](SCREENING.md) · [Marginal](SIGNEDFIBER.md) · [Joint matching](MATCHING.md) · [Verification](VERIFY.md)

On the two-link blocking fiber take the Wilson-only Haar density
\(W\) and the massless signed density \(S\), at the same coupling
\(\beta>0\) and with the same admissible cutoff \(c\). The cut here
is the physical `opposite N`. For \(P_A(t)=\mathrm{Tree.lift}(A,t)\),
measure the difference
\[
 d_A(t)=\frac{1}{t^2}\left[
 \log\frac{S(1)}{S(P_A(t))}-\log\frac{W(1)}{W(P_A(t))}
 \right].
\]
Equivalently, [`HardStep.raw`](ChargeLimit/MIDResponse.lean) multiplies
the difference of the two scaled costs by \(\beta/(4t^2)\).
`measured` gives the removable value as the difference of the two
actual finite-coupling coefficients times \(\beta/4\).
The common Haar integral cancels. In the positive neighborhood
of vacuum this difference is the negative Pfaffian log secant.
Consequently \(d_A(0)\) also equals
\((G^{\rm signed}_N-G^{\rm gauge}_N)[A,A]/2\).

Let \(D_N(t)=(d_{A_c}(t)+d_{A_s}(t))/C_N\) with the
[transverse profiles and Wilson cost](WAVES.md). For \(N\ge4\)
and \(i\ne j\),
\[
 D_N(0)=\frac{2}{3\pi^2}\log N+O(1).
\]
The error at zero is independent of both \(c\) and \(\beta\).
[`HardStep.limit`](ChargeLimit/MIDPaired.lean) even lets both
change with the period. [The finite part](APFINITE.md)
converges under the same hypotheses.

## Finite amplitude

For each fixed admissible cutoff there are \(\delta,K>0\),
independent of \(N\) and \(\beta>0\), such that
\[
 |t|N^2<\delta
 \quad\Longrightarrow\quad
 |D_N(t)-D_N(0)|\le K(|t|N^3)^2.
\]
Both marginal densities are positive on these probes. The estimate
includes \(t=0\). [`measured_limit`](ChargeLimit/MIDLimit.lean)
proves the same slope along arbitrary diverging periods with
\(|t|N^3\) bounded. No rate of growth of the coupling is required.

* A constant half-turn about the first color direction reverses
  every link in the single-color chart. The original massless
  integral is therefore even wherever regularity holds. See
  [MIDFlip](ChargeLimit/MIDFlip.lean).
* Apply the [uniform analytic estimate](MASSLESSJET.md) through
  degree three at \(t\) and \(-t\). The odd term cancels, leaving
  a fourth-order remainder bounded by a constant times
  \(t^4\mathrm{Forest.mass}(A)^2\), proved in
  [MIDQuartic](ChargeLimit/MIDQuartic.lean).
* [MIDRead](ChargeLimit/MIDRead.lean) applies the estimate inside
  the common positivity neighborhood. The two squared lengths add
  to \(N^4\), while \(C_N\ge N^2\). Dividing by \(t^2 C_N\)
  gives the [stated bound](ChargeLimit/MIDAmplitude.lean).

The difference isolates the matter contribution. Controlling a
single integrated response also requires the gauge term and a
comparison to the classical action on the constrained fiber.
