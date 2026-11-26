# Maxwell scalar and the October stress-trace coefficient

Independent AI scope review by OpenAI Codex for Li Botao, November 26, 2026.

In the source's four orthonormal Euclidean axes, $R_{\mu i}$ denotes an orthogonal matrix with its row index lowered by the Euclidean metric $\delta_{ij}$. All axis labels run from 0 to 3. The source defines $\mathrm{wedge}(R)_{\mu\nu ij}=R_{\mu i}R_{\nu j}-R_{\mu j}R_{\nu i}$. Expanding the two factors and applying row orthogonality to the independent axis sums gives
$$
\begin{aligned}
\sum_{\substack{0\le i,j<4\\\mathrm{Euclidean\ metric}}}
 \mathrm{wedge}(R)_{\mu\nu ij}\,\mathrm{wedge}(R)_{\rho\sigma ij}
 &=\delta_{\mu\rho}\delta_{\nu\sigma}-\delta_{\mu\sigma}\delta_{\nu\rho}
   -\delta_{\mu\sigma}\delta_{\nu\rho}+\delta_{\mu\rho}\delta_{\nu\sigma}\\
 &=2(\delta_{\mu\rho}\delta_{\nu\sigma}-\delta_{\mu\sigma}\delta_{\nu\rho}).
\end{aligned}
$$
At $(\rho,\sigma)=(\mu,\nu)$ the result is zero on the diagonal and two on each of the twelve ordered off-diagonal pairs. This gives `Trace.total_wedge` with total $24$. [Wedge definition and orthogonal reflection][house] · [Submitted diagonal calculation][free]

At distinct positions $x,y$, write $r=\|x-y\|$. For equal colors the curvature covariance is $\mathrm{wedge}(\mathrm{house}(x-y))_{\mu\nu ij}/(\pi^2r^4)$ since $4\,\mathrm{normal}=1/\pi^2$. Distinct colors have zero covariance. Each `actionScalar` supplies a factor $1/4$ and uses both orientations of each plane. The two cross-pairings of the Wick squares contribute equally. Summing the equal colors leaves `G.lieDim`, the real dimension of the gauge Lie algebra. Thus the separated free scalar bond equals
$$
\left(\frac14\right)^2\!\cdot 2\cdot24\cdot
\frac{G.\mathrm{lieDim}}{\pi^4r^8}
=\frac{3\,G.\mathrm{lieDim}}{\pi^4r^8}.
$$
This derivation uses the primitive curvature covariance and the quadratic Wick rule. The free Maxwell stress itself has identically zero trace by `Trace.trace_free`. [Propagator normalization][normal] · [Color covariance][color] · [Action scalar, traceless stress and quadratic Wick rule][free]

The frozen 13-headline usage inventory places `total_wedge`, `scalar_pair` and `reference_pair` outside its reachable declarations. The continuum proof uses a second derivation for the polynomial `square4`: `YM.Trace.curl_squares` gives the same $24$, `YM.Trace.wick_norm` gives the scalar bond, and `YM.Trace.Verse.tagline` combines it with transport of the centered physical trace and the Wilson running coupling. For the pure gauge coefficient $b_0=11\,G.\mathrm{casimir}/(48\pi^2)$, the calibrated trace coefficient $d_2=-b_0/2$ gives the selected centered stress-trace limit
$$
\lim_{r\downarrow0}r^8\log^2(r^{-1})\,\mathrm{traceTwo}(r)
=\frac{12d_2^2}{b_0^2}\frac{G.\mathrm{lieDim}}{\pi^4}
=\frac{3\,G.\mathrm{lieDim}}{\pi^4}.
$$
For $SU(2)$ the value is $9/\pi^4$. In the calibration, the two comparison probes have limiting responses $0$ and $-4$. Their exact cancellation equation and the measured Wilson response $-G.\mathrm{slopeConstant}$ fix $d_2=-G.\mathrm{slopeConstant}/4$. The centered trace then transports with factor $4d_2$ and $G.\mathrm{slopeConstant}=2b_0$. [Second free derivation][constant] · [Its time-axis evaluation][probe] · [Two-probe calibration][ward] · [Wilson normalization and trace transport][slope] · [Physical trace comparison][day] · [Public separated trace][challenge]

For a light adjoint Majorana gluino, the missing input is a comparison for the Ward-normalized **full** stress tensor on a critical Wilson–Majorana trajectory. It must control mixing of the gauge scalar with allowed gluino operators and the remainder in separated correlations under the same signed Pfaffian normalization, while calibrating the coupling including the gluino contribution. The established microscopic product law tests fixed fine-lattice supports. The physical trace requires a separated continuum limit before the two points approach one another. [Original gluino-source scope][majorana] · [Physical comparison required in the October proof][endpoint]

The replacement directly imports `YM.Next.MAXWELL.House` and `YM.TraceExtension.Foundation.Dilate`. Its `maxwell_wick_norm` has the same `Gauge`, `Register`, two-point configuration, distinctness premise and `quad (Bel L)` conclusion as `YM.Trace.wick_norm`. It unfolds `square4` into its ordered plane sum, transports both labels to the separated Wick moment using `free_polynomials`, expands both linear slots, then applies `chains_read` to each pair of planes. The latter is proved from the two cross-contractions and the color-diagonal propagator. The final axis sum uses `maxwell_curl_squares`, which uses `maxwell_total_wedge` and `polarized_wedge`. [Actual scalar label][label] · [Separated polynomial transport][polynomial] · [Primitive two-pair rule][chain] · [Lean derivation](OctoberMaxwellScalar.lean)

I matched the fourteen cited October source files against Git tree `3456e5e75cf8d4cd558955a5c7638fba2d68f464`. I also checked all 256 polarized entries by exact rational arithmetic for the reflection normal to $(1,2,3,4)$ and for its product with the reflection normal to $(2,1,1,-1)$. Lean reports `propext`, `Classical.choice`, and `Quot.sound` for all four replacement-module declarations named above.

[house]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/MAXWELL/House.lean#L15-L79
[free]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Trace/FreeScalar.lean#L18-L129
[normal]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Maxwell/PotentialKernel.lean#L16-L20
[color]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/MAXWELL/Kernel.lean#L162-L173
[constant]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/TraceExtension/Foundation/Constant.lean#L10-L52
[probe]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/TraceExtension/Pith/Probe.lean#L54-L63
[ward]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/TraceExtension/Chart/Laurel.lean#L52-L78
[slope]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/TraceExtension/Chart/Nectar.lean#L60-L84
[day]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/TraceExtension/Verse/Day.lean#L41-L69
[challenge]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/ChallengeSpec.lean#L145-L175
[endpoint]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/TraceExtension/Endpoint.lean#L36-L64
[label]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/TraceExtension/Foundation/Dilate.lean#L63-L68
[polynomial]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Push/STRESS_FLUX/FreeTests.lean#L17-L24
[chain]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Push/STRESS_FLUX/Pairing.lean#L219-L230
[majorana]: ../wilson/signed_window/critical_mass_signed_local_wick.md
