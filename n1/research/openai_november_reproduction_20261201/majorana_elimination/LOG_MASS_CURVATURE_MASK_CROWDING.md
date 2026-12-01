# The fixed-negative curvature mask is crowded at logarithmic mass

**Scope.** Use the original Wilson gauge law and original temporal-AP signed Majorana partition. Take \(V=N^4\), \(\beta=4\log N\), \(m=-d\), and \(0<d\le B/\beta\) for fixed \(B\). In the [curvature-mask reduction](sparse_wilson_majorana_endpoint.md), replace its fixed lower cutoff \(d_0\) by any \(d_0(N)\le d\). Keep the same local curvature sum and the same value-one threshold \(d_0^2/4\) for its scalar mask \(\zeta_x\). The local sum can use \(1-q_p\), or its absolute-center variant \(1-q_p^2\), with its fixed numerical prefactor. Define \(K_N=\#\{x:\zeta_x<1\}\). Then for fixed sufficiently large \(A=A(B)\) and all large \(\beta\),
\[
 {1\over Z_m}\int e^{-\beta E(U)} |p_m(U)|
     {\bf1}_{K_N\ge A V\beta^{-1/5}/\log\beta}\,dU
 \le e^{-cV\beta^{-1/5}} .
 \tag{1}
\]
Consequently the dilute tilted rank \(12|S|\), with \(S=\{x:\zeta_x>0\}\), is not retained by this specific construction near the logarithmic mass. This is an absolute-integrand bound for the indicated event in the true signed normalization, not a new signed probability interpretation, nor an estimate of the physical inverse or the location of a Ward zero.

## Conditional gauge anti-concentration

For any fundamental oriented link \(e\), condition on all other links. Its Wilson conditional density is proportional to \(\exp(s v\cdot u)\) on the unit quaternion sphere, with \(u\in S^3\) the link and \(|v|\le6\) the real staple vector. Normalize by integrating in the cap of angular radius \((1+s|v|)^{-1/2}\) at the maximizer. This cap has Haar measure at least \(c(1+s|v|)^{-3/2}\), and its exponential weight is at least the maximum times \(e^{-1/2}\). Thus the conditional density is at most \(C(1+s)^{3/2}\) relative to normalized Haar, uniformly in the exterior. A plaquette containing \(e\) once is a left/right transform of that Haar variable or its inverse. Its conditional probability of falling within chordal radius \(\rho\) of either central element is at most \(C(1+s)^{3/2}\rho^3\). The cap union merely changes \(C\). This covers \(1-q_p^2\le C d^2\) by choosing \(\rho=C'd\), since \(1-|q_p|\le1-q_p^2\). The same bound covers \(1-q_p\le C d^2\).

Select, at each site \(x\), the plaquette in the fixed positive \(1,2\) orientation anchored at \(x\), and its positive-1 edge from \(x\) as the private link. This plaquette is one summand in the mask's neighborhood. The inequality \(\zeta_x<1\) implies the selected plaquette has one of the indicated small chords. For any \(k\) distinct selected sites greedily retain at least \(k/3\) sites without neighboring anchor pairs separated by one step in direction 2. For these retained sites no private link lies in another retained plaquette, so each retained event other than the current one is measurable outside the current private link. Taking one full exterior conditional at a time yields a uniform product bound on all retained events. This uses no independence of the true gauge probabilities.

By a union bound over all sets of \(k\) sites, at \(d\le B/\beta\) and \(s\asymp\beta\) there is \(C_0>0\) with
\[
 \mathbb P_{\mathrm g,s}(K_N\ge k)
 \le \binom{V}{k}\big(C_0\beta^{-3/2}\big)^{k/3}
 \le \exp\big[k(\log(eV/k)-(\tfrac12+o(1))\log\beta)\big].
\]
In particular the all-small sufficient chart used by the [admissible absolute-pressure argument](admissible_absolute_pressure.md) at radius \(O(d)\) has pure probability at most \(\exp(-cV\log\beta)\).

## Original signed normalization

Use the box trace-norm estimate (1), free clipping count (2), and physical signed pressure from the [original signed endpoint comparison](endpoint_pfaffian_pressure.md). With box side \(\ell=\lfloor\beta^{1/4}\rfloor\) and clipping threshold \(r=\beta^{-1/20}\), its pointwise argument gives, for \(H_r=\prod_{\rm skew\ pairs}\max(r,\sigma_i)\),
\[
 \log H_r-\log p_m(I)
 \le C V\big(\beta^{-1/5}+\beta^{3/10}\sqrt{E/V}\big)
 \le C V\beta^{-1/5}+ C\beta^{4/5}E .
\]
The last step uses \(2\sqrt{\beta E/V}\le1+\beta E/V\). The signed lower comparison has \(Z_m/(Z_{\rm g}(\beta)p_m(I))\ge\exp[-C V(\beta^{-1/5}+N^{-1})]\) on the whole mass cap. Put \(s=\beta-C\beta^{4/5}\), positive for large \(\beta\). The pure mean-energy bound \(O(V/u)\) at stiffness \(u\) on the segment \([s,\beta]\) gives \(Z_{\rm g}(s)/Z_{\rm g}(\beta)\le\exp[C V\beta^{-1/5}]\). It follows for every event \(D\) that
\[
 {1\over Z_m}\int_D e^{-\beta E} H_r\,dU
 \le \exp[C V\beta^{-1/5}]\mathbb P_{\mathrm g,s}(D).
\]
Only the comparison law uses \(s\); the signed denominator and physical fields remain those at \(\beta\). At \(k=\lceil AV\beta^{-1/5}/\log\beta\rceil\) the entropy is \(\log(eV/k)=(1/5+o(1))\log\beta\), strictly below the private-link exponent \(1/2\). Taking \(A\) large pays the comparison and proves (1), since \(|p_m|\le H_r\). The donor's pointwise cofactor bound also allows any fixed-degree original undivided mark with at most polynomial exterior source Gram norm, by paying the corresponding fixed power of \(r^{-1}\) and that polynomial. These factors are negligible compared with \(e^{-cV\beta^{-1/5}}\).

The same conclusion holds with \(|p_m|/Z_m\) replaced by \(|p_m|/Z_{\rm abs}\), since \(Z_{\rm abs}\ge Z_m\). For the regular-reference tilt only the coarser crowding bound at \(A V/\log\beta\) is asserted: the original Wilson operator has uniformly bounded norm and the scalar tilt has norm at most one, hence the regular matrix norm is uniformly bounded and \(|p_*|\le e^{CV}\). The pointwise saturated-contraction reduction, valid at each positive \(d_0(N)\), gives \(Z_*\ge Z_{\rm abs}\ge Z_m\). Pairing these with the whole-cap \(Z_m\ge e^{-CV}Z_{\rm g}\) gives the coarser regular-reference statement with probability at most \(e^{-cV}\), without extrapolating any fixed-\(d_0\) rate.

**Implication.** The existing curvature threshold guarantees a gap by placing the imaginary tilt on essentially all sites at logarithmic mass, rather than isolating a small residual of large-curvature defects. An extension of the fixed-negative scheme to the physical window needs a fluctuation-centered or low-mode-selective regularizer (or an independently proved parameter change with the same actual gap and cofactor identities). This does not rule out a different regularizer, prove a near-pole lower, or change score.

