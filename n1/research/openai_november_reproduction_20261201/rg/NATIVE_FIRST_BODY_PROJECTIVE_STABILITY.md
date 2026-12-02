# Projective transfer bound for the common first-shell body

Use the actual positive tagged predictor/noise kernel of the
native first-body coarse construction. In a fixed shared chart,
its dependence on the output links has the form
\(\exp[k\sum_e \operatorname{Re}(V_e\overline{Q_e})]\)
times a factor independent of \(V\), with unit quaternions,
fixed \(k\ge0\), and \(Q_e\) depending on the incoming state and
tag. The same *positive* additional weight, if any, is included
in both inputs. For two positive incoming densities, let
\(\phi=\log(F/G)\) have oscillation \(D\).

Interpolate \(G e^{s\phi}\) and differentiate its log output.
For outputs \(V,V'\), the two conditional incoming distributions
have likelihood log-ratio oscillation at most
\(2k\sum_e|V_e-V'_e|\), by the quaternion dot product.
A likelihood log oscillation \(L\) implies total variation at most
\(\tanh(L/4)\) (optimize over its two extremal ratios, with mean one).
Hence integration in \(s\) gives the following local modulus of
the log-ratio of the two outputs:
\[
 \big|\log(F_{\rm out}/G_{\rm out})(V)
       -\log(F_{\rm out}/G_{\rm out})(V')\big|
 \le D\tanh\!\left(\frac k2\sum_e |V_e-V'_e|\right).
\]
A projective normalization constant cancels. The corresponding
global contraction coefficient is at most \(\tanh(k n_b)\) for
\(n_b\) output links, which need not be bounded away from one.

For conjugation-invariant inputs and a covariant chart, first
link derivatives at the identity vanish. On a curve
\(V_e=\exp(sA_e)\), the log Hessian of one output is the expectation
of \(Y+X^2\), with
\(X=k\sum_e\operatorname{Re}(A_e\overline{Q_e})\) and
\(Y=k\sum_e\operatorname{Re}(A_e^2\overline{Q_e})\).
Indeed the general identity is \(\mathbb E Y+\operatorname{Var}X\)
and the first derivative is zero here. The incoming distributions
of the two copies at \(V=I\) have total variation at most
\(\tanh(D/4)\). Since \(Y\) has oscillation at most
\(2k\sum |A_e|^2\) and \(0\le X^2\le k^2(\sum |A_e|)^2\),
the relative Hessian error is at most
\[
 \tanh(D/4)\left[2k\sum_e|A_e|^2+
                         k^2(\sum_e|A_e|)^2\right].
\]
This local bound is independent of inactive links for fixed
directions. It is a first positive-body gauge stability result
for a common kernel only. It does not compare a changing chart or
regulator, contract the retained Grassmann coefficients, or supply
the same-history signed Ward/mass tuning. The body cannot by itself
control those coefficients: \(1+(m+a)\chi_1\chi_2\) and
\(1+(m+b)\chi_1\chi_2\) have identical positive bodies.


For an actual local first-lift perturbation one can take the
accretive native \(L=D+Q^\dagger Q\), gap \(\eta>0\), and add a
one-site positive mass perturbation \(\delta P\), rank \(12\).
If the common lift and gap are retained, its positive oriented
Pfaffian weight has
\[
 0\le \frac{d}{d\delta}\log\operatorname{Pf}(C(L+\delta P))
       =\tfrac12\operatorname{Re}\operatorname{Tr}[(L+\delta P)^{-1}P]
       \le 6/\eta .
\]
The orientation-independent constant from \(C\) cancels in the
logarithmic derivative. This follows from accretivity of the inverse
and its operator norm bound. The positive ratio then has log
oscillation \(D\le6\delta/\eta\), giving the preceding local
gauge-Hessian stability for this actual supported perturbation.
A one-site mass perturbation is not the uniform physical mass
knob, and the bound is on the common first body's gauge response.
