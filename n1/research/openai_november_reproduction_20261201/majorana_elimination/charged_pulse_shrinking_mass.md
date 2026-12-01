# The charged pulse benchmark in the shrinking negative-mass window

Start from the exact two-pulse identity and oriented **restricted**
Pfaffians in [charged pulse response](charged_pulse_response.md).
Use first the same untwisted spatial grid and the original AP seam,
with no extra holonomy. Write \(d=N/3-3\), \(E=|\log(1+m)|\),
\(\theta=2\epsilon_N\) with \(N\theta\to\pi/16\).
For \(m\to0\), \(m\ne0\), \(NE\to\infty\), the restricted
same/opposite-pulse preference satisfies
\[
 \frac{N^2e^{2Ed}}{(NE)^{3/2}}\log\frac{p_{++}}{p_{+-}}
 \ \longrightarrow\
 \frac{\pi^2}{64}\left(\frac{3}{4\pi}\right)^{3/2}.
\]
In particular this is superpolynomially small **unscaled** for
\(m=-b/\beta\), \(b>0\), \(\beta=4\log N\).
The exact free gap \(E\) in the exponential cannot be replaced by
\(|m|\) there: \(N(E-|m|)\) does not tend to zero. This is a
benchmark for the particular Cartan pulses, not a gauge-integrated
Ward preference or physical pole calculation.

## Uniform moving Gaussian scale

At \(p=2\pi n/N\), set \(y=n/\sqrt{NE}\). With
\(A=1+m+\sum_i(1-\cos p_i)\), the full Wilson dispersion identity
gives
\[
 \cosh\omega-\cosh E=\frac{|p|^2}{2}(1+O(|m|+|p|^2))
 \quad (|p|\to0),
\]
uniformly in this mass sequence. For example expand
\(\frac12[A+(1+\sum\sin^2p_i)/A]\) at \(A=1+m\);
the coefficient from the nondispersive Wilson shift is
\(O(|m|)\) while the \(\sin^2\) coefficient tends to \(1/2\).
On bounded \(y\), \(|p|/E=O((NE)^{-1/2})\), hence
\[
 2d(\omega-E)\longrightarrow \frac{4\pi^2}{3}|y|^2 .
\]
For domination one has globally on the centered Brillouin cube
\(\omega-E\ge c|p|^2/(E+|p|)\) for all sufficiently small mass.
Near zero the preceding expansion gives a lower bound on
\(\cosh\omega-\cosh E\), and \(\omega\le C(E+|p|)\) bounds
the mean-value derivative. Outside a fixed origin neighborhood,
the uniform Wilson doubler exclusion gives a positive gap as
\(m\to0\). It follows that
\(2d(\omega-E)\ge c\min(|y|^2,\sqrt{NE}|y|)\).
The tail is integrable uniformly in the rescaled mesh: for
\(|y|\ge1\) and \(NE\ge1\) use \(Ce^{-c|y|}\) and standard
lattice-shell counts. Compact convergence and the rescaled
momentum Riemann sums give the Gaussian integral
\((3/(4\pi))^{3/2}\).

The donor's bound \(\|G(0)\|\le 1/A\) and the exact thermal
two-arc \(G(\pm d)\) estimates are uniform in \(m\).
On bounded \(y\) the reverse-arc ratio is at most
\(e^{-(N-2d)E}\to0\); the first coefficient of the direct arc
tends to \((\operatorname{sgn}m\,I\pm\gamma_0)/2\) after
extracting \(e^{-\omega d}\). Its leading connected spin
trace in the ordered opposite-sign subtraction is \(4\),
for either sign of \(m\). The donor identity therefore limits
the rescaled per-mode term to that Gaussian with coefficient
\(4(N\theta)^2\); the \(O(\theta^3 e^{-2d\omega})\) error has the
same dominator and vanishes after normalization. The unshifted
momentum grid makes the single-pulse determinants cancel exactly.

The same limit holds uniformly for the four extra Cartan twists
in the subregime \(NE/\log N\to\infty\), which includes
the stated logarithmic mass. Spatial shifts only translate the
rescaled momentum grid; temporal twist phases cancel on the
direct arc and the reverse terms are uniformly negligible.
The extra one-pulse contribution lies in nonzero Fourier
frequencies that are coordinate multiples of \(N\).
Use the donor's analytic strip of width \(3E/4\), with
uniform \(|g_\eta|\le C\theta/E\) there: the Wilson complex
shift is \(e^{3E/4}-1<|m|\) with a gap of order \(E\),
and \(\theta/E\to0\). Its grid term is therefore bounded by
\(C N^3(\theta/E)e^{-3EN/4}\); after multiplying by the
stated normalization it tends to zero when \(NE/\log N\to
\infty\). Positivity of both restricted Pfaffians at all twists
holds eventually from their free gap \(|m|\) and pulse
perturbation \(O(\theta)=o(|m|)\).
Uniformity carries the same ratio asymptotic to their positive
Haar averages over the four Cartan holonomies. No other gauge
fields are included in that average.
