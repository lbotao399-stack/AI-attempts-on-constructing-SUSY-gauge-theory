# Exact decision in two native diagonal clock contrasts

Use the original positive-transfer Ward clock, with the two unequal AP arcs and the same physical current \(\chi=E+B\). Denote the unpolarized and \(\gamma_0\)-polarized rows by \(c_2,c_1\), respectively. Put \(G=-\partial_0^c c_2\), \(A=\partial_0^c c_1\) and \(W=c_1A+c_2G\). Let \(\Delta_j=\partial_0^c(c_j^E-c_j^B)\) be the actual diagonal clock contrast in the same trace, not the difference of two independently normalized experiments.

The centered clock generator is selfadjoint and commutes with \(\gamma_0\) in this trace. Therefore the real parts of the mixed electric–magnetic terms cancel in pairing \(E-B\) against \(E+B\), in both channels. In the native endpoint identities \(P/Z^2=G\tau_2+A\tau_1\) and \(\widehat\delta/Z^2=c_1\tau_2-c_2\tau_1\), this means \(\tau_1=(-G+\Delta_2)/2\), \(\tau_2=(A+\Delta_1)/2\). Hence
\[
 2P/Z^2=G\Delta_1+A\Delta_2,\qquad
 2\widehat\delta/Z^2=W+c_1\Delta_1-c_2\Delta_2.
\]
In particular the two sign directions have coefficient determinant \(-W\); for \(W>0\) neither test can be thrown away without additional information. For \(G>0\), elimination also gives
\[
 \widehat\delta/Z^2=\frac{W}{2G}(G-\Delta_2)+\frac{c_1}{G}P/Z^2.
\]
This converts a signed \(P\) bound plus one diagonal contrast bound into a determinant check. It does not require measuring a mixed Gram separately. Use exact arithmetic or the support function of a joint error region in these directions.

For a folded cross-check, on each unequal pair choose the dominant arc, with \(\gamma_0\) sign \(s\), gap \(\omega\), and arc contrast \(z=(w_d-w_r)/(w_d+w_r)\). Use \(X=sz\), \(Y=s\sinh\omega\) under the normalized full-current measure \(\mu\), giving equal-gap contributions \(X=Y=0\). Set \(v=(\|E\|^2-\|B\|^2)/\|\chi\|^2\) on the nonzero-current sector; on a zero-current sector the raw contrast is zero. Then \(c_1/c_2=\mu X\), \(A/c_2=-\mu Y\), \(G/c_2=\mu(XY)\), \(\Delta_1/c_2=-\mu(Yv)\), \(\Delta_2/c_2=-\mu(XYv)\). This reproduces both identities directly. Both ordered weights were retained in the independent replay (8,800 exact identities on 800 finite complex trace fixtures). The diagonal contrasts on the unrestricted heavy endpoint are still unmeasured. A local source projection, or a restricted ensemble lacking the native positive transfer, cannot supply them.
