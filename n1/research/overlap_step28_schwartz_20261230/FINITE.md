# Finite amplitudes at logarithmic inverse coupling

[Zero-amplitude result](LOGWINDOW.md) · [Wilson integral on the true section](SLOPE.md) · [Massless determinant](INTEGRATEDLOG.md)

Use the two real phases of the first nonzero transverse Fourier wave
of a coarse \(N^4\) lattice. The gauge and signed readings \(G(t),S(t)\)
are [`measuredGauge` and `measuredSigned`](ChargeLimit/CouplingPair.lean).
For nonzero \(t\), subtract the **actual classical minimum at that same
amplitude** from each of the two costs. Then multiply the sum by
\(\beta/(4t^2 C_N)\), with \(C_N\) the paired free Wilson cost.
At zero each reading uses its removable value.

[`finite_logarithm`](ChargeLimit/FiniteWindow.lean) constructs a single
admissible cutoff and \(C,\delta,B,K>0\). For every \(N\ge4\),
\(\beta\ge C\log N,\ |t| N^2\le\delta\), and every ordered pair
\(i\ne j\), the two gauge and the two signed densities are strictly
positive. The same bounds hold with either sign of the amplitude,
\[
 |G(t)|\le B+K(|t|N^3)^2,\qquad
 \left|S(t)-\frac{2}{3\pi^2}\log N\right|\le B+K(|t|N^3)^2.
\]
The error relative to the corresponding *finite-volume,
finite-temperature* coefficient at zero is separately bounded by
\(K'(|t|N^3)^2\) for each reading
([`Setup.increments`](ChargeLimit/FiniteDelta.lean)).

* The [two phase estimates](ChargeLimit/FiniteDirection.lean)
  use \(C_N\ge N^2\) and the \(N^8t^2\) bound in [SLOPE](SLOPE.md).
* The signed-minus-gauge increment uses the independent
  [massless ray estimate](ChargeLimit/MIDAmplitude.lean).
  [Positivity](ChargeLimit/FiniteSigns.lean) comes from the actual
  gauge Haar law and the massless Pfaffian branch near the cold field.
  The Pfaffian remains signed in the definition of the model.
* [`FiniteReadings.joint`](ChargeLimit/FiniteLimit.lean) allows
  \((|t|N^3)^2=o(\log N)\) along arbitrary growing periods and
  couplings in the same band. Dividing by \(\log N\) gives limits
  \(0\) and \(2/(3\pi^2)\), respectively. Bounded \(|t|N^3\)
  is one sufficient condition, with an \(O(1)\) remainder.
  The explicit [amplitude estimate](ChargeLimit/FiniteScale.lean)
  shows the chart restriction eventually holds.

This one-step result gives no assertion of positivity on the
whole gauge configuration space. Its amplitude interval shrinks with
volume. In particular it gives no fixed-amplitude thermodynamic limit.
