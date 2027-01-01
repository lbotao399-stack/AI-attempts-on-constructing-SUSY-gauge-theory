# A direct one-step measurement from three densities

[Nonzero-amplitude estimates](FINITE.md) · [Classical normalization](AXIAL.md) · [Verification](VERIFY.md)

For a fixed ordered transverse pair \(i\ne j\), use the two real waves
\(A_c,A_s\) of [WAVES](WAVES.md), one in each phase of the first
harmonic. Write \(V_a(t)=\mathrm{Tree.lift}(A_a,t)\). The choice
\(p=g\) uses the Wilson Haar marginal, \(p=s\) uses that marginal
times the real gluino integral at the physical antiperiodic cut. Put
\[
 R_p(\beta,N,t)=
 \frac{\rho_{p,\beta}(V_c(t))\rho_{p,\beta}(V_s(t))}
      {\rho_{p,\beta}(1)^2},
 \qquad
 D_p(\beta,N,t)=-\frac{\log R_p(\beta,N,t)}{\beta t^2}.
\]
This expression contains no classical minimization. At \(t=0\) use
the actual paired Taylor coefficient in the same units. These
definitions are [`Channel.secant`](ChargeLimit/DirectChannel.lean)
and [`Channel.ratio`](ChargeLimit/DirectDensity.lean), related by
[`DirectWindow.physical`](ChargeLimit/DirectError.lean) for \(t\ne0\).

Let \(B_N\) be the exact paired coarse Schur cost. With
\(\lambda=4\sin^2(\pi/N)\) and \(C_N=N^4\lambda/8\),
[the exact computation](AXIAL.md) gives
\[
 B_N=\frac{C_N}{1+6\lambda/(32+\lambda)+5\lambda/(96+\lambda)}.
\]
Set \(b_g=0,\ b_s=2/(3\pi^2)\).

## Quantitative theorem

[`direct_logarithm`](ChargeLimit/DirectWindow.lean) constructs one
admissible cutoff and \(C,\delta,B,K,M>0\), independent of the period,
temperature, direction, channel and amplitude. For every \(N\ge4\),
\(\beta\ge C\log N,\ |t|N^2\le\delta\), the three densities in each
ratio are positive and
\[
 \left|\beta\left(\frac{D_p}{B_N}-1\right)-b_p\log N\right|
 \le B+K(|t|N^3)^2+M\beta(|t|N)^2 .
\]
The logarithmic threshold is existential. In particular there is no
upper bound on the constant \(C\) establishing coverage of a specific
physical bare trajectory.

To see the source of the third term, denote the sum of the two
same-amplitude classical minima of \(4S_W\), divided by \(4t^2\),
by \(B_N(t)\). The [quartic estimate](ChargeLimit/DirectClassical.lean)
and the identity \(\mathrm{mass}(A_c)+\mathrm{mass}(A_s)=N^4\) imply
\(|B_N(t)-B_N|/C_N\le M'(|t|N)^2\)
([`classical_pair`](ChargeLimit/DirectPair.lean)).
[`Channel.uncenter`](ChargeLimit/DirectIdentity.lean) restores that
term to the physical reading in [FINITE](FINITE.md).
[Scale conversion](ChargeLimit/DirectScale.lean) uses the exact
Schur multiplier, with error \(O(N^{-2})\).

## Joint limits

For \(\beta\ge C\log N\), [`DirectWindow.tracking`](ChargeLimit/DirectLimit.lean)
gives
\[
 \frac{D_p}{B_N}=1+\frac{b_p\log N}{\beta}+o(1)
\]
whenever \(|t|N^2\le\delta\) eventually and \(t^2N^6=o(\beta)\).
The conditions both follow from \(t^2N^6=o(\log N)\).
For \(\beta=\kappa\log N,\ \kappa\ge C\), in this latter amplitude
range the limits are \(1\) and \(1+2/(3\pi^2\kappa)\).
[`DirectWindow.density_limit`](ChargeLimit/DirectLog.lean) states
the result using the ratio directly for every eventually nonzero
sequence. For instance one can take \(t=N^{-3}\).

The gauge part integrates a single constrained two-link fiber. Its
bounded remainder does not supply the gauge determinant accumulated
by a multiscale flow. These are real one-step observables at small
amplitude. There is no conclusion here about the continuum target.
