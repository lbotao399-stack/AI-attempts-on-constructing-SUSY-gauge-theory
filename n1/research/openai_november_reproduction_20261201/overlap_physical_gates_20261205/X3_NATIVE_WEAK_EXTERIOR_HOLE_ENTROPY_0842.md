# X3: native weak-exterior entropy rules out ambient use of the existing signed fibers

Work throughout with the literal absolute law of the positively micro-mass-augmented transported C14 polarized mark. Write its real raw coefficient as \(n(U)\), \(\mu_\beta=Z_{\rm abs}^{-1}|n(U)|e^{-\beta E_W(U)}C_{\rm col}(U)\,dH^{4V}(U)\), \(V=N^4\). The true Wilson deficit \(E_W\) is nonnegative and the genuine collar is bounded above by one (a fixed per-face normalization is harmless). The previous original marked pressure proves
\[
  \sup_{\rm admitted}|n(U)|\le e^{CV},\qquad
  Z_{\rm abs}\ge e^{-CV}(1+\beta)^{-3(3V+1)/2}
\]
with exactly this mass, mark, actual terminal and denominator; see X3_NATIVE_ABSOLUTE_THERMAL_PRESSURE_0712.md. The proof below uses these physical bounds, not an independent surrogate probability.

## Gauge-saturated holes and exact tree gauge
For \(0<\delta\) small, define \(B_{\delta,k}\) by existence of one periodic site gauge under which all but at most \(k\) links among the \(3V\) spatial and \((N-1)N^3\) nonwrapping temporal links are within \(\delta\) of identity in the fundamental round \(SU(2)\) distance. All true wrapping temporal gauge links are left unconstrained. The exceptional locations may be chosen by the configuration; no fixed chart count is assumed. This estimate also works for \(k=0\) and does not force a tame Polyakov loop.

Put the actual Haar gauge field in temporal tree gauge, with its \(N-1\) nonwrap links per spatial column set to identity. This is an exact Haar disintegration: the original path variables (rooted at the time-zero slice in each column) are integrated out by Haar invariance, and all spatial links plus the wrapping links still jointly have product Haar. Gauge covariance of the adjoint donor, terminal and literal mark preserves the absolute law and the AP fermion sign. To upper bound raw Haar measure of \(B_{\delta,k}\), it suffices to count possible witnesses in this gauge. At a nonhole time edge a witnessing \(q_{t,x}\) obeys \(d(q_{t+1,x},q_{t,x})\le\delta\), because the actual tree-gauge link is identity. No temporal drift condition is used at a hole.

Fix any hole pattern \(H\) with \(k_s\) spatial and \(k_t\) nonwrap temporal holes. Use a maximal separated \(\delta\)-net in \(SU(2)\), cardinal at most \(C\delta^{-3}\), with at most \(C\) points at distance \(3\delta\) of each net point. These facts follow from Haar volume comparability to radius cubed and disjoint balls of radius \(\delta/2\). Round every witness site to some net point at distance at most \(\delta\). Each column starts with \(C\delta^{-3}\) choices. At a nonhole time step the rounded next point is within \(3\delta\) of the previous rounded point, yielding at most \(C\) choices; at a hole allow the entire net afresh. Thus the number of rounded witnesses is at most \(e^{CV}\delta^{-3(N^3+k_t)}\), even for time-dependent gauges and arbitrary hole locations.

For a fixed rounded gauge, each nonhole spatial link must lie in a ball of radius \(3\delta\) around its rounded transported identity. Bi-invariance and the triangle inequality justify the radius; these balls have Haar mass at most \(C\delta^3\). Distinct spatial links are independent under exact temporal tree gauge. Spatial holes and all wraps cost no Haar factor. Hence for this pattern
\[
 H^{4V}(B_{\delta,H})\le
 e^{CV}\delta^{9V-3N^3-3(k_s+k_t)}.
\]
There are at most \(2^{4V}\) possible patterns, including the choice that will later define any sequence of movable-link fibers, and if \(k_s+k_t\le k\) the smallest exponent bounds their sum. Thus
\[
 \mu_\beta(B_{\delta,k})\le
 \exp[CV+\tfrac32(3V+1)\log(1+\beta)]\,
       \delta^{9V-3N^3-3k}
 \tag{1}
\]
whenever the exponent is nonnegative. To obtain (1), discard only the pointwise factors \(e^{-\beta E_W}\le1\) and the bounded true collar in the numerator, apply the raw physical coefficient envelope, and divide by the proved original absolute pressure. No gauge-only normalization, signed ratio, or modification of the kinetic/contact operator is made. For example \(\delta=C_0/N\), \(\beta=4\log N\) and \(k=o(V)\) give
\[
 \mu_\beta(B_{\delta,k})\le
       \exp[-(9-o(1)) V\log N].
\]

## Application to the two actual growing opposite-sign sectors
Both anchors of X3_NATIVE_GROWING_INTERCELL_WHOLE_FIBERS_0812.md have true links \(O(N^{-1})\) from identity in their static frame or their exact periodic Cartan time frame, with constants set by the fixed physical amplitudes. The allowed original exterior perturbation is \(O(N^{-1})\) in supremum link norm about those anchors. Each selected intercell link, including every hot filling of that link, may be counted as a hole. Therefore the **entire** union of the old opposite-sign neighborhoods and all their growing movable-link families, not just their good cap restrictions or their nominal frozen slices, belongs to \(B_{C_0/N,k}\). Allowing polynomially many patterns, all exponentially many patterns with at most \(k=o(V)\) holes, or arbitrary gauge copies does not repair the entropy deficit. Since
\[
 \frac{\left|\int_{B} n(U)e^{-\beta E_W}C_{\rm col}\,dH^{4V}\right|}{Z_{\rm abs}}
 \le \mu_\beta(B),
\]
even assigning all signs constructively on that union gives a superexponentially small absolute-normalized ambient contribution. Likewise the one-way stationary flux of any reversible native full-law kernel carried by a transition incident to that union is at most its measure (or twice it if both directions are counted), regardless of the proposal or acceptance mechanism. The exact same-fiber signs remain valid: a large conditional sign concentration on a rare exterior is not a large signed integral.

For typical-family searches the proof points to broad originally thermal backgrounds, or local control on only a bounded number of genuinely protected regions with all other exterior coordinates integrated, rather than producing still more microscopic holes in the same weak globally constrained background. Nothing here bounds the sign or prevalence of an unrelated, not globally weak native family, or lifts the C14/X3 gate.
