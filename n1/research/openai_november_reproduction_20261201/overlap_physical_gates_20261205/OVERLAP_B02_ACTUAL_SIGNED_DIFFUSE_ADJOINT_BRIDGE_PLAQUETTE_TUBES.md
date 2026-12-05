# Signed actual adjoint bridge from plaquette tubes for diffuse AP one-field probes

This controls the previously unsigned marked bridge in the free AP Wilson comparator for a genuine family of half-local primitive sources, with the **original normalized massless Pfaffian gauge law**, not pure gauge and not a frozen replacement. It applies to slowly growing spatial and temporal packets on the isotropic \(\beta_N=4\log N\) sequence, and leaves the actual unfiltered inverse-soft trace as an explicit remaining condition. No score/B02 closure.

## Sources and covariant matching across the reflection plane

Use the canonical untwisted massless adjoint overlap with actual \(W_\beta\) collar and AP temporal line. Write \(d\nu=P_0\,d\mu_g/Z_{\rm phys}\) for its full normalized positive vacuum gauge law. Its actual pressure estimate gives, for each spatial or temporal plaquette orientation and location, \(\mathbb E_\nu d_p^2\le C\log(2+\beta)/\beta\), \(d_p=\|1-U_p\|_{\rm op}\). Translation invariance holds for the AP fermion after moving the real seam sign back by the sign change of its even-dimensional site variables. No independence between links or between this law and the source is assumed.

Choose a bounded smooth local adjoint marker \(\Phi_{t,x}\) of the spatial fields in the slice \(t\), based at the source site \(x\), using the same translated gauge-covariant rule on all considered sites/times. For example take the traceless su(2) vector part of finitely many bounded-length spatial Wilson words based at \(x\). It suffices that the rule be uniformly Lipschitz in the sum of the operator-norm link differences on a fixed patch, with link count/scale denoted \(L_0\). An actual one-field source is a sum of such local gauge-invariant color contractions with the adjoint Majorana field, fixed spin \(\Gamma\)-chirality and a deterministic smooth spatial/temporal profile \(\psi(t,x)\) of bounded \(\ell^2\) norm. This is a primitive linear source, not a saturated dual top. Its rows need no temporal Wilson line; the transports below are comparison gauge fixing only. Allow support in positive times \(1\le t\le T_s\) and a spatial box of side \(O(L_s)\). Use reflected sites \(1-t\) at the same \(x\), with all these paths short compared to the other physical cut as \(N\to\infty\).

For comparison choose the lexicographic half-local trees that first reach the desired time at one root spatial location \(x_0\) and then reach \(x\) by a spatial stem of length \(O(L_s)\). Join the positive and negative roots by the **actual** temporal cut link \(g_\partial\) at \(x_0\) between times 0 and 1. This is the joint tree frame of the previously established collar/filtered comparison, up to harmless choices of lexicographic paths with the same box area bound. Let \(f_\pm\) be the color profile arrays straightened to the separate roots, with spin/time reflection factors already in the fixed free reflected spin kernel. The signed gauge comparison involves exactly \(f_-\) and \(\operatorname{Ad}(g_\partial)f_+\), at the **same actual** field configuration.

## Exact plaquette tube estimate and lower bound under the true gauge law

Let \(g_{t,x}\) be the actual product along the time column from \((1-t,x)\) to \((t,x)\), oriented to map the plus endpoint's frame back to the minus endpoint's frame. For a corresponding spatial edge \(e=(x,y)\) in the two slices, the fundamental relation
\[
 \|U_{1-t,e}-g_{t,x}U_{t,e}g_{t,y}^{-1}\|
 \le \sum_{p\in\operatorname{tube}(e,t)} d_p
\]
follows by telescoping across the \(2t-1\) actual time-space plaquettes on the column strip. A one-layer case is exactly the relevant plaquette up to conjugation. A multi-layer proof consists of subtracting consecutive spatial links transported down their two columns; each difference is conjugated or multiplied by unitaries and leaves the same norm. The adjoint version costs at most a factor two.

Apply this to each link in the marker's Lipschitz patch and along the spatial stem. Gauge covariance of the marker compares \(\Phi_{1-t,x}\) to \(\operatorname{Ad}(g_{t,x})\Phi_{t,x}\) by the patch tubes; comparing the two stem transports telescopes over the stem tubes. The temporal parts of the two half-local trees and \(g_\partial\) compose exactly into the time column at the root, with no substitute holonomy. Each straightened difference at a source mode is therefore bounded by
\(C|\psi(t,x)|\sum_{p\in{\cal T}_{t,x}}d_p\), where \(|{\cal T}_{t,x}|\le C T_s(L_s+L_0)\). Triangle inequality in \(L^2(d\nu)\) uses only per-plaquette pressure, not a bound on the maximum over the entire source box and not an independence assumption. Summing the squared spatial/temporal weights gives
\[
 \mathbb E_\nu\| f_- - \operatorname{Ad}(g_\partial) f_+\|_{\ell^2}^{\,2}
 \le C\|\psi\|_2^2 T_s^2(L_s+L_0)^2\,\frac{\log(2+\beta)}{\beta}.
\]
All gauge tensors are actually transported; replacing the bridge by \(1\) before fixing these frames would not prove this inequality.

Let \(R_W\) be twice the free AP Wilson reflected one-field kernel on the positive-time support, compressed to the source \(\Gamma\) block. It is positive by the free Wilson transfer (compression preserves positivity) and acts trivially on color. The signed actual marked comparator is
\(\mathbb E_\nu\langle f_-,(R_W\otimes\operatorname{Ad}g_\partial)f_+\rangle\), with \(\Theta\) conjugation in the left inner product. Since the color rotation is unitary and commutes with \(R_W\), its real part is exactly
\[
 \tfrac12\mathbb E_\nu\left[
    \|R_W^{1/2} f_-\|^2+\|R_W^{1/2} f_+\|^2
    -\|R_W^{1/2}(f_--\operatorname{Ad}g_\partial f_+)\|^2\right].
\]
This is an ordinary polarization identity in the **true physical gauge law**, not reflection positivity of that law. In particular it retains the positive two half norms even if one chooses to bound the negative term by collar errors.

## Free AP time-block bound uniform in the spatial cutoff

For spatial momentum \(p_{\rm sp}\), put \(c=1+\sum_i(1-\cos p_i)\) and \(a=c^2+1+\sum_i\sin^2p_i\). The Wilson denominator is \(a-2c\cos p_0\). If \(a>2c\), set \(\Delta=(a^2-4c^2)^{1/2}\) and \(0<\lambda=(a-\Delta)/(2c)<1\). Periodize the infinite tridiagonal Green function with the **actual antiperiodic** winding signs. For a temporal separation \(0\le r\le N\),
\[
 G_r=\frac{\lambda^r-\lambda^{N-r}}{\Delta(1+\lambda^N)} .
\]
The spatial numerator contribution has norm \(|\sin p_{\rm sp}||G_r|\le C\) since \(\Delta^2\ge4c|\sin p_{\rm sp}|^2\). The temporal sine term uses the neighboring Green difference, and for each \(1\le r\le N-1\),
\[
 |G_{r+1}-G_{r-1}|
 \le \frac{2(1-\lambda^2)}{\Delta}=\frac{2\lambda}{c}\le2 .
\]
At \(p_{\rm sp}=0\), the free AP denominator has no temporal zero, so the limit is continuous, with the exact one-dimensional spin response already checked in the primitive marker calculation. Both reflection interfaces are accounted for by antiperiodic periodization; replacing the denominator by a periodic clock would change this limit. Thus every reflected time-to-time block has norm \(\le C\), independent of the volume. Restricting to \(T_s\) times gives \(\|R_W\|\le C T_s\). Consequently the actual comparator lower bound is
\[
 \operatorname{Re}G_W^{\rm br}\ge
 -C\|\psi\|_2^2 T_s^3(L_s+L_0)^2\,\frac{\log(2+\beta)}{\beta}.
\]

## Diffuse spatial mismatch also controlled from actual tubes

For a translation-covariant finite Wilson-word marker, neighboring site markers in a slice can be compared by sliding the word by one spatial step; telescoping through spatial plaquettes gives the transported difference on that step. The two spatial stems to their common root differ by a loop filled with at most \(C L_s^2\) unit squares (contractible lexicographic paths). Thus after the same tree straightening the \(L^2(d\nu)\) norm of each nearest-neighbor marker difference is bounded by \(C(L_s^2+L_0)\sqrt{\log(2+\beta)/\beta}\). The discrete product rule
\(\psi_x\Phi_x-\psi_y\Phi_y=(\psi_x-\psi_y)\Phi_x+\psi_y(\Phi_x-\Phi_y)\) in the sum over spatial neighbors gives
\[
 \left(\mathbb E_\nu\|W_{\rm sp}f_\pm\|_{\ell^2}^2\right)^{1/2}
 \le C\left(L_s^{-2}+(L_s^2+L_0)\sqrt{\log(2+\beta)/\beta}\right)
\]
for a smooth normalized diffuse envelope with \(\|W_{\rm sp}\psi\|_2=O(L_s^{-2})\), where \(W_{\rm sp}=\sum_i(1-\cos p_i)\). This bounds the actual quartic-in-spatial-momentum overlap/Wilson mismatch in the filtered comparator by the square of the displayed expression, via Cauchy–Schwarz after the two stencil factors. No derivative regularity of arbitrary gauge-fixed source rows is inferred.

Combine with the existing actual collar-polynomial comparison and the uniform free AP unfiltering error. For example with \(L_s\to\infty\) and \(T_s,L_s\le \beta^{1/500}\), fixed \(L_0\), \(\epsilon=\beta^{-1/100}\), all the signed marked-bridge, stencil, filtered collar and free unfiltering terms tend to zero. The remaining conditional term in the actual unfiltered normalized primitive form is explicitly \(C\sqrt{|S_{\rm src}|\tau_\epsilon}\), with the **true same-vacuum inverse-soft window** \(\tau_\epsilon\) from the previous comparator note. Thus for this genuine family the gauge bridge is no longer an unsigned hypothesis, but the inverse-soft sector still must be controlled, especially after physical source renormalization; a source rescaling multiplies these explicit errors and the target form by its squared size. This is not an estimate for arbitrary source functionals of an entire half history, nor a proof of graded RP, nor a score change.

The exact checker replays 8,990 rational AP tridiagonal recurrences, sine bounds and ordered genuine non-Abelian tube telescopings. The actual normalized physical bound is analytic using the established pressure estimate, not a sampled gauge sign.
