# Global N36 Wilson series certificate and a raw contraction obstruction

On \(N=36\), set \(x_p=\beta(1+\operatorname{tr}U_p/2)\in[0,B]\), \(B=8\log36<28.669\). Use \(T_K(x)=\sum_{j=0}^K x^j/j!\); the constant action shift cancels. The omitted relative scalar tail \(1-e^{-x}T_K(x)\) increases in \(x\). For \(K=96\), \(x\le B\) and \(M=6\cdot36^4=10,077,696\),
\[
0\le 1-\widetilde W/W\le M\frac{36^{-8}B^{97}}{97!(1-B/98)}<1.3\cdot10^{-16}.
\]
Use the upper rational \(28669/1000\) only in the positive powers and denominator; \(e^{-B}=36^{-8}\) exactly. Two histories give \(2.6\cdot10^{-16}\). Keep all Pfaffian/AP/source polynomials exact; this relative gauge error still requires a signed first-moment margin against the RMS error. Expressing the signed integral relative to \(\widetilde W\) costs an additional division by \(1-\epsilon\) in the error tolerance.

After expansion into characters, the kernel \(T_{96}(\beta(1+\chi_{1/2}(g h^{-1})/2))\) has strictly positive coefficients in all representation labels \(n=2j=0,\ldots,96\): the highest-weight term of the degree-\(n\) tensor power already supplies label \(n\), and other coefficients cannot cancel it. Its exact Peter–Weyl separation rank is \(\sum_{n=0}^{96}(n+1)^2=308945\). In one orientation at one time cut, alternate starts in that spatial direction to select \(18\cdot36^2=23,328\) link-disjoint crossing plaquettes. A tensor product of those individually separated kernels has raw rank \(308945^{23328}>10^{128000}\). This only diagnoses the naive uncompressed boundary algorithm, not the rank after gauge projection or any global integral lower bound.
