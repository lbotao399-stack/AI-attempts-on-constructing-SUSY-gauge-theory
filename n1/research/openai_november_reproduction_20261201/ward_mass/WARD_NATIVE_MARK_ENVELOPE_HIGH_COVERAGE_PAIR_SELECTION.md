# High-coverage exact conditional pair selection in the original marked envelope

Use the exact Wilson pair-conditional sampler for \(|b_1|,|b_2|\ge4\) in [the nonaligned staple note](WARD_HEATBATH_GLOBAL_DOBRUSHIN_OBSTRUCTION.md). Selection of a favorable pair need not discard a fixed bad-shell fraction or inspect the Pfaffian sign. Here \(S(U)=\sum_p(1-\operatorname{Re}U_p)\), \(V=N^4\), and \(q\) is a common positive envelope of the original raw signed projected one-history rows with \(|f|\le q\); its law is normalized \(q e^{-\beta S}d{\rm Haar}\). Do not substitute the unsigned Pfaffian ensemble for this actual mark-weighted law.

For either active link of a candidate pair, the sum of the five excluded-face deficits is \(5-q_e\cdot b_e\ge5-|b_e|\), so a bad resultant \(|b_e|<4\) costs more than one unit of those genuine deficits. Uniformly translating the pair gives conditional failure fraction \(\le 10 S(U)/V\) for every configuration by counting face occurrences. Draw \(K\) candidate translations one at a time with disjoint full staple footprints. Each earlier candidate eliminates only a bounded number of translations, so \(K\le cV\) guarantees at least \(V/2\) eligible choices throughout. Conditional on \(U\), the probability all candidates fail is bounded by
\[
 \min(1,20 S(U)/V)^K .
\]
For the first selected eligible pair, every earlier failure and the chosen success depend only on its frozen exterior. Thus conditioning on those events does not change its pure Wilson two-link conditional law. Use the exact coupled acceptance sampler or certified shared-plaquette quadrature; independent one-link Gaussian rules do not integrate the interaction. The original signed projected responses are read on the accepted links, without selection by their sign.

## Native envelope tail without a matched pressure conjecture

Choose the unconditioned common \(q\) to include the absolute value of one original signed raw \(c_2\) row (already used by the current bracket). At a static quantized unit Cartan magnetic-flux anchor, this row is nonzero: the aligned clover has magnitude of order \(N^{-2}\), its valence color is neutral, and the periodic spatial projection selects the free spatial zero mode at AP lag \(t=N/3\). The two free temporal factors \(2^{-(t-1)}/(1+2^{-N})\) and \(2^{-(N-t-1)}/(1+2^{-N})\) have magnitude difference bounded below by \(c 2^{-N/3}\) at large \(N\). With the spatial row normalization the divided \(c_2\) is at least \(cN^{-4}2^{-N/3}\) in absolute value, irrespective of the coherent sign convention. The actual unmarked heavy sea has a configuration-wise uniform gap at this plaquette-near-flat anchor, so its Pfaffian magnitude is \(\ge e^{-CV}\). The anchor action before \(\beta\) is \(O(1)\).

On product Haar-coordinate cubes of link radius \(r=\beta^{-1/2}\) about the anchor one has \(\beta S\le C V\). The row, including the Pfaffian, is a polynomial of fixed quaternion degree (at most nine per link for separated clover pins). Its absolute integral over any one such cube is at least a constant times \(r^3\) times its absolute value at the cube center. For this uniform inequality use quaternion stereographic coordinates normalized to the cube scale: after multiplying by the bounded denominator \((1+|x|^2)^d\) the restriction has fixed finite polynomial degree; evaluation is bounded by the \(L^1\) norm on the fixed cube. Haar Jacobians are uniformly comparable. The same inequality successively across all links, followed by the anchor value, gives
\[
 Z_q(\beta)=\int q\,e^{-\beta S}\,d{\rm Haar}\ \ge e^{-CV}\beta^{-6V}.
\]
This uses no sign continuity of the cofactor in the cubes. The coarse unconditioned cofactor norm and finite row-count bound give \(Z_q(\beta/2)\le e^{C'V}\), with the **same envelope** \(q\) at both temperatures. Therefore for \(A>12\) fixed and sufficiently large \(N\),
\[
 \Pr_{q,\beta}\{S>A V\log\beta/\beta\}
 \le \exp[-(A/2-6)V\log\beta+C''V].
\]
At \(K\asymp(\log N)^2\) the lost raw signed mass for each row, relative to \(Z_q(\beta)\), is at most
\((20A\log\beta/\beta)^K+\exp[-c V\log\beta]\), superpolynomially small. This makes a genuine native high-coverage **conditional** scheme in coarse envelope units; it remains valid when the local sign flips. It does not say the signed normalizer or the relevant projected mean is on this envelope scale, does not evaluate the accepted signed readout, and does not solve exterior sampling. If a later Rao–Blackwell absolute envelope is much smaller by cancellation, recheck the scale instead of reusing this bound as a relative one.
