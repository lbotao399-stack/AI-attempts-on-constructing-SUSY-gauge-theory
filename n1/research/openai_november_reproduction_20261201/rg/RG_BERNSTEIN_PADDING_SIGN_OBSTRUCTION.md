# Mass-root sign: why high Bernstein degree is not a certificate

The [confluent mass-root test](RG_CONFLUENT_FINITE_DEPTH_ROOT_BERNSTEIN.md) needs a certified nonzero physical determinant and a derivative margin. Degree elevation alone can take exponentially many coefficients even for a quadratic: \((x-\frac12)^2+\varepsilon\) has degree-\(n\) Bernstein coefficient
\[
 b_k=\varepsilon+\tfrac14-k/n+k(k-1)/(n(n-1)).
\]
At even \(n\) its central coefficient is \(\varepsilon-1/[4(n-1)]\), so a positive coefficient floor requires \(n>1+1/(4\varepsilon)\). Local subdivision is different: on a centered interval of width \(w\), the correction is only \(w^2/[4(n-1)]\). The toy permits logarithmic depth in \(1/\varepsilon\) by shrinking that interval, but does not bound the number of cells needed near multiple unknown troughs.

Also the bounded polynomial \(T_n(2x-1)\) has exact degree-\(n\) coefficients \((-1)^{n-k}\binom{2n}{2k}/\binom{n}{k}\), obtained by expanding the real part of a \(2n\)-th power in \(\sqrt{x},\sqrt{1-x}\). Central coefficient magnitude grows exponentially even though its uniform value bound is one. Hence high formal cofactor degree alone provides no efficient error estimate, and independent precision intervals can lose cancellations. Work on a certified local bracket with low-order derivative enclosures of the combined \(E\) prior to taking absolute values.

A common factor of all rows at a fixed configuration cannot generally be canceled from their gauge integrals. In the two-point example \(x=\pm1\) equally weighted with common factor \(1+mx\), the ratio \(\mathbb E[x(1+mx)]/\mathbb E[1+mx]\) is \(m\), not zero. Only a common configuration-independent nonzero factor cancels, or an exact compensated change of proposal law. No native two-depth root interval is proved.
