# A measurement at nonzero amplitudes

[Real determinants](REALWAVE.md) · [Finite parts](HOLONOMY.md) · [Longitudinal control](LONGITUDINAL.md) · [Nonlinear Haar contrast](PREDICTION.md)

Fix \(m>0\), let \(q=2\pi/N\) and set \(\mu=qm\). Use the two
real paths \(V_s(t)\) with \(s=\cos,\sin\), in link direction \(i\)
and wave direction \(j\ne i\), on the period-\(N\) torus. Write
\(G_{s,c}\) and \(Q_{s,c}\) for the periodic scalar and vector
matrices at mass \(\mu\) and charge \(c\). All three colours enter.
Use \(p(V)\) for the real part of the actual zero-source AP gluino
integral on \(V\), and \(S\) for the Wilson plaquette sum without
the coupling. The [observations](ChargeLimit/GSCost.lean) are
\[
\begin{aligned}
 E(t)&=\sum_{s,c}\left(
  \frac12\log\left|\frac{\det Q_{s,c}(t)}{\det Q_{s,c}(0)}\right|
  -\log\left|\frac{\det G_{s,c}(t)}{\det G_{s,c}(0)}\right|\right),\\
 P(t)&=p(V_{\cos}(t))p(V_{\sin}(t))/p(1)^2,\qquad
 A(t)=\sum_s S(V_s(t)),\\
 X_g(t)&=E(t)/A(t),\qquad X_*(t)=(E(t)-\log P(t))/A(t).
\end{aligned}
\]
There is no derivative, external zero-mode subtraction or Taylor
normalization in these readings. The gauge term uses the regulated
one-loop reference. The [fully nonlinear fibre law](DIRECT.md) is
a separate result with its own normalization.

[The quantitative theorem](POLYNOMIAL.md) now allows every eventually
nonzero sequence with $|t_N|N^3\to0$, in particular $N^{-4}$.
The argument below also covers arbitrarily prescribed tolerances.

## Quantifiers

[Secant.experiment](ChargeLimit/GSStep.lean) gives a sequence
\(0<\delta_N\le N^{-4}\) depending on \(m\), common to **all
twelve** ordered transverse pairs. For each such pair and every
sequence with \(0<|t_N|\le\delta_N\) eventually, the scalar and
vector determinants at both amplitudes \(0,t_N\) are eventually
nonzero. All three gluino factors, \(P(t_N)\) and \(A(t_N)\) are
eventually positive. With the constants of [HOLONOMY](HOLONOMY.md),
\[
 X_g(t_N)=-\frac{11}{3\pi^2}\log N+c_{ij}(m)+b_i(m)+o(1),
 \qquad
 X_*(t_N)=-\frac{3}{\pi^2}\log N+c_{ij}(m)+b_i(m)+f_{ij}+o(1).
\]
For any two diverging periods with ratio tending to \(a>0\), the
corresponding differences converge to their respective logarithmic
coefficients times \(\log a\), even with independent signed amplitudes
in the windows. [Window.step](ChargeLimit/GSStep.lean) works along
arbitrary filters.

## Construction and limitation of the windows

[GSFlip](ChargeLimit/GSFlip.lean) and [GSEven](ChargeLimit/GSEven.lean)
pair the two charged roots by Weyl reflection. Each real energy is
even with value and derivative zero at the origin. [GSVector](ChargeLimit/GSVector.lean)
and [GSMatter](ChargeLimit/GSMatter.lean) prove the separate limits
after division by \(t^2\). The same division sends the Wilson
denominator to \(C_N>0\) for \(N>1\). Therefore for **any** prescribed
positive tolerances \(\epsilon_N\), [GSWindow](ChargeLimit/GSWindow.lean)
and [GSWidth](ChargeLimit/GSWidth.lean) supply widths on which
both readings differ from their quadratic limits by less than
\(\epsilon_N\). This holds for every \(N>1\) and every signed
nonzero amplitude in the closed bound. Taking \(\epsilon_N=1/N\)
gives the claim by [GSLimit](ChargeLimit/GSLimit.lean). The cap
\(N^{-4}\) is imposed by shrinking the widths. No power-law lower
bound on their size follows from this argument.
