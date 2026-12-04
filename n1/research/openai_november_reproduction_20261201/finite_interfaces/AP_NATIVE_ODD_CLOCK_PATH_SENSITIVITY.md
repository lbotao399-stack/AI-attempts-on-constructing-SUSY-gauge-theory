# Same-trajectory stability for the native odd-band certificate

This continues AP_NATIVE_THREE_CLOCK_ODD_BAND.md. Keep the same original AP transfer, complete odd source and signed partition on an actual parameter path \(\theta=(m,g)\); the path may also change the physical unit \(a_N\). Pick stride \(q\le N/6\), odd if the cutoff period is odd. A fixed \(u>0\) bounds the desired physical gap band whenever \(u\le\inf_\theta[\cosh(q a_N(\theta) E)-1]\). All actual clock reads for the probe remain at integer slots. No nearby or critical-path clock measurements are assumed here.

## The certificate is a norm ratio of exact original-source differences

On the common transfer Hilbert–Schmidt representation write \(B=T^{N/4}O T^{N/4}/\sqrt Z\) for the centered amplitude (fractional powers are auxiliary); \(D=H_{\rm left}-H_{\rm right}\) in lattice time units, \(T=e^{-H}\). The norm of \(e^{rD/2}B\) is the original oriented \(C(N/2-r)^{1/2}\); use the prescribed reflected/symmetric pairing when required. Introduce the contraction-free differences and sums
\[
 X_q=\cosh(qD)-1,\qquad Y_q=(e^{qD/2}-e^{-qD/2})/\sqrt2 .
\]
Define \(F=B\) on even periods, and \(F=2^{-1/2}(e^{qD/4}B,e^{-qD/4}B)\) on odd periods, with the direct-sum Hilbert norm. In either case put \(E_1=Y_q F\). All terms mean literal placements of the same complete test with positive left and right transfer powers. Then
\[
 M_0=\|F\|^2,\qquad M_1=\|E_1\|^2,\qquad
 M_2-2aM_1+a^2M_0=\|E_{2,a}\|^2,\quad E_{2,a}=(X_q-a)F.
\]
Indeed \(Y_q^2=X_q\succeq0\), and the odd direct-sum averaging weights the centered spectral measure by \(\cosh(q\omega/2)\). This is an identity for the **original signed normalization**, not the norm of a fixed-field propagated block. \(E_{2,a}\) requires placements at most \(5q/2\) from the midpoint in the squared-norm clocks, hence within the native AP arcs. Their inner products reduce to just the same integer-clock readings. Choose either \((E,c)=(E_1,\sqrt u)\) or \((E_{2,a},u-a)\) for any \(a<u\). The actual band mass lower bound in the three-clock note is
\[
 L_{\rm band}=\|F\|^2-\|E\|^2/c^2 .
\]
With \(c\|F\|>\|E\|\), it certifies an actual odd signal at \(N/3\), not just a favorable determinant. This difference-amplitude formulation can avoid bounding the changes of two large, nearly cancelling raw clocks independently.

## A quantitative path certificate with a common slope removed

At each finite cutoff regard \(F(s),E(s)\) as vectors in the same native realization, along a differentiable parameter path \(s\mapsto (m(s),g(s))\) carrying the same source. Include any source motion/contact completion in the actual derivatives. Let \(\alpha(s)\) be any real common scalar slope, \(A(s)=\int_0^s\alpha\,ds\), and suppose the combined original path responses have certified integrals
\[
 R_F(s)=\int_0^s e^{-A(r)}\|\dot F(r)-\alpha(r)F(r)\|\,dr,\qquad
 R_E(s)=\int_0^s e^{-A(r)}\|\dot E(r)-\alpha(r)E(r)\|\,dr .
\]
Integrating the rescaled vector derivatives and applying the triangle inequality gives
\[
 c\|F(s)\|-\|E(s)\|
 \ge e^{A(s)}\big[c\|F(0)\|-\|E(0)\|-cR_F(s)-R_E(s)\big].
\]
A positive certified right side \(\delta(s)>0\) yields \(L_{\rm band}\ge\delta(s)^2/c^2\). An absolute uniform score witness thus needs a uniform positive margin or a separate true lower bound on the native \(G_0(s)\). In fact the latter may be combined with the projective estimate
\[
 \frac{\|E(s)\|}{\|F(s)\|}
 \le\frac{\|E(0)\|+R_E(s)}{\|F(0)\|-R_F(s)}
\]
when the denominator is positive; this cancels even an uncontrolled common positive factor. No comparison to a bare free clock substitutes for that normalization.

A scalar alternative does not require differentiating the auxiliary fractional powers or choosing a parameter-independent amplitude frame. Set \(P=\|F\|^2\), \(Q=\|E\|^2\), both exact combinations of original integer clocks. Then \(r=Q/P\) satisfies exactly \(\dot r=(\dot Q-r\dot P)/P\) where \(P>0\). The vacuum derivative and any common multiplicative source slope cancel before this division. Indeed if \(\tilde P=Z P,\tilde Q=Z Q\) are the original unnormalized clock combinations, \(\dot r=(\dot{\tilde Q}-r\dot{\tilde P})/\tilde P\). The derivatives are those of the original integrals: the coupling inserts the original action derivative, mass/source differentiation uses the exact cofactor response and selected contact derivatives, and no logarithmic Pfaffian derivative at zeros is required. Bound this single signed centered contrast from above and integrate along the actual trajectory to control \(r<c^2\). Again a native lower bound on \(P\) is separately needed for nonvanishing. The same algebra can be used between matched geometries via synchronized data, but not by inserting unrelated free-site slopes.

## Scale and limits

To turn the result into a continuum lower bound, apply it at the **actual** tracked \(m_N,g_N\) with a physical cutoff \(E\) fixed and \(c\) derived from that scale, preserving the already chosen renormalized source and physical clock. For temporal extent \(Na_N\) tending to a finite positive value, \(q\asymp N/12\) gives a fixed positive \(u\); if it varies, use the common lower bound above or work pointwise. The proof is only a sufficient stability or exclusion tool: if the seed is screened inside the strict strip, its original \(P=G_0\) already tends to zero and this criterion supplies no actual odd signal. It does not prove the needed original signed path response, critical mass existence, restoration of the full continuum product, or a scoring increase.
