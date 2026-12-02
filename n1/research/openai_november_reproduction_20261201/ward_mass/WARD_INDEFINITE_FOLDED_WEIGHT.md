# Using the folded Ward weight without assuming positivity

Use the original AP transfer pairing at \(t=N/3\) and the complete current \(\chi\), derivative \(D\), and residual \(R=D+\tfrac34\gamma_0(\chi^E-\chi^B)\). In the coherent positive transfer formulation, the reversing orientation carries the conjugate source amplitudes and interchanges the two \(\gamma_0\) spins. At gap \(\omega\), combine the two arcs \(w_d,w_s\); the folded spin coefficient at the original clock is
\[
c_\sigma(\omega)=\frac{(G+\sigma A)w_d+(G-\sigma A)w_s}{w_d+w_s}
=G+\sigma A\tanh[(N/2-t)\omega].
\]
Here \(A\) is the signed spin slope and \(G\) the scalar slope. This rewriting requires the same adjunction for the original derivative and residual marks; dropping a contact or changing a reversal sign would change the identity.

In the case \(G>0\), even if \(|A|>G\), the soft region \(\tanh[(N/2-t)\omega]<G/|A|\) is positive in both spins. Let \(M_\pm\) be the exact masks \(c_\sigma\gtrless0\); zero coefficients need no treatment. Define \(E=R-M_-D\), so on the adverse band \(E\) is precisely the projected electric--magnetic combination. The repository normalization is exactly
\[
\frac{3P}{2Z^2}
=-\|M_+D\|_{c}^2+
\operatorname{Re}\langle M_+D,M_+E\rangle_{c}
-\operatorname{Re}\langle M_-D,M_-E\rangle_{|c|}.
\]
The apparently positive bad-band derivative square cancels; it is not thrown away. Using the exact Ward null reader, subtract an arbitrary scalar multiple of \(\gamma_0\chi\) from \(E\). Thus if \(Q\) is the projection off that reader in the positive \(|c|\) norm, \(\|QE\|_{|c|}\|D\|_{|c|}<\|M_+D\|_c^2\) suffices for negativity. It is sharp against an arbitrary projected error with a prescribed norm since the signed functional is represented by \(\operatorname{sign}(c)D\), already orthogonal to the null. It does not claim that native \(E\) has that size.

For opposite cuts keep \(c_\sigma\) and both masks at their original clock. The scalar arc sum \(w_t(\omega)\propto\cosh[(N/2-t)\omega]\) is log-convex in \(t\). Therefore one may bound the mixed norm at \(t\) by Cauchy with reader norm at \(t+k\) and residual norm at \(t-k\), or the reverse. The exact shifted Riesz reader at \(t-k\) multiplies the original signed reader by \(w_t/w_{t-k}\); orthogonality is then exact at the shifted cut. The actual adverse-band electric--magnetic comparison remains open.
