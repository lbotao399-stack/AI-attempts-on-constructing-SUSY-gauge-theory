# The finite transverse experiment

[Full momentum sum](POLARIZATION.md) · [One-loop matching](MATCHING.md) · [Verification](VERIFY.md)

Write \(h=2\pi/N\), with \(N>1\). Choose the link direction \(i\),
the direction of propagation \(j\) and the third color
\(T=-i\sigma_3/2\). On the MID lattice take the real and imaginary
parts of
\[
   a(x)=\exp\bigl(ih(x_j-\mathrm{cut}_j-1)\bigr).
\]
These are two separate real perturbations \(A_c,A_s\).
Only their sum of quadratic responses is used. The choice of the
origin of phase matches the AP eigenbasis. A common phase change
rotates the two inputs by an orthogonal \(2\times2\) matrix.

## Exact subtraction

The longitudinal case \(i=j\) is a finite gauge transform at every
amplitude. Indeed \(a/(1-e^{ih})\) is a periodic primitive in the
outgoing-minus-incoming convention. See [APGauge](ChargeLimit/APGauge.lean)
and [APWard](ChargeLimit/APWard.lean). The normalized gluino
integral itself is constant on these paths, so each longitudinal
logarithmic response vanishes.

To compare with a transverse probe, keep \(i\) fixed and change
the direction of propagation from \(i\) to \(j\). The sum of
the two Wilson vertices of order two is independent of that direction
since \((\Re a)^2+(\Im a)^2=1\). Hence the `oneHop` term cancels
exactly. The two first-order transfers carry net weights \(1/2,1/2\)
after summing the real profiles. This includes \(N=2\), at which
the two transfers land at the same label. See
[APAmplitudes](ChargeLimit/APAmplitudes.lean).

Define \(K_i(p,q)\) by `realKernel` in [APReal](ChargeLimit/APReal.lean).
It is the real part of `twoHop` with \(P,Q\) the Wilson vertices
at \((p,q),(q,p)\), without the external profile factors.
The spin-color matrix at the first transfer is
\[
 P=-\tfrac12(e^{iq_i}-e^{-ip_i}) I\otimes L+
       \tfrac12(e^{iq_i}+e^{-ip_i})\gamma_i\otimes L.
\]
Set
\[
 \Delta_j K_i(p,h)=\tfrac12[K_i(p,p+h e_j)+K_i(p,p-h e_j)]-K_i(p,p).
\]
`Screening.discrete` identifies the sum of the original two
quadratic coefficients of the massless logarithm with
\[
 \mathcal L_{ij}=\sum_{p\in\mathrm{AP}}
       [\Delta_j K_i(p,h)-\Delta_i K_i(p,h)].
\]
Zone crossing, the seam signs and all trace multiplicities are
included. `Screening.seam` proves equality of the combined response
across choices of cut.

## Denominator

For \(i\ne j\), [`wilson_limit`](ChargeLimit/APNormalization.lean)
takes the sum of the literal single-orientation Wilson actions on
the same pair of MID probes, divides by \(t^2\) and gives
\[
  C_N=N^4 (2\sin(h/2))^2/8>0.
\]
Thus `screening` is \(-\mathcal L_{ij}/C_N\) in the conventional
\(S_W=\sum_{\square}(1-\operatorname{tr}U_{\square}/2)\) units.
The ratio using \(4S_W\) is one quarter of this value. The
denominator here is the bare MID comparison action. The actual
two-link fiber minimization has its own Schur coefficient.
