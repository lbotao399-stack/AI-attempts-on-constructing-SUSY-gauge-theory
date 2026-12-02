# Positive Wilson-path supplier for mesoscopic mixed odd defects

Use the actual transfer pair and normalization of [the mesoscopic test](ODD_MESOSCOPIC_MIXED_DEFECT.md). Let \(F=A^{1/2}, H=K^{1/2}\), so \(B=FH\), \(T=H A H\), \(T'=F K F\). The actual full Wilson \(K\) is a symmetric positive operator with \(0\preceq K\preceq I\) and a normalized strictly positive scalar Haar transition density. Work first on the full gauge-link/Fock space. Let \(O_0\) be a gauge-invariant odd Hermitian Fock multiplier independent of the gauge links, and \(X\) an equivariant odd Hermitian multiplication trial. Then \(O_0\) commutes with \(H\). More generally the calculation assumes that commutation, which a gauge-dressed native multiplier need not satisfy.

For \(\ell=2j+1\le N/2\), \(B_\ell=(T')^j FH\), and \(E_\ell=CH\) where \(C=X(T')^j F-(T')^j F O_0\). The true path integral for \(C\) uses the \(j\) sequential Markov steps \(U_0,\ldots,U_j\) with matrix difference
\[
 D=X(U_0)W-W O_0(U_j),\qquad W=F(U_0)A(U_1)\cdots A(U_j).
\]
This order follows directly by expanding \(F K F\); no kernel assumption is made for \(H\). Forward Jensen for \(C\varphi\) at \(U_0\) and integrating under invariant Haar gives \(C^\dagger C\preceq R_R\), a multiplication bound \(R_R(U_j)=\mathbb E_{\rm reverse}(D^\dagger D\mid U_j)\). The same argument for \(C^\dagger\varphi\) gives \(CC^\dagger\preceq R_L(U_0)=\mathbb E_{\rm forward}(DD^\dagger\mid U_0)\). Accordingly \(E_\ell E_\ell^\dagger=C K C^\dagger\preceq R_L\), and \(E_\ell^\dagger E_\ell\preceq H R_R H\). Compression to the physical Gauss space preserves these inequalities, so
\[
 M_\ell(X,O_0)\le
 Z^{-1}\{\operatorname{Tr}_{\rm phys}[(T')^{N-\ell}R_L]
        +\operatorname{Tr}_{\rm phys}[T^{N-\ell}H R_R H]\}.
\]
The right side uses the unchanged original thermal partition and positive traces; the complete difference is squared before applying Jensen, preserving its interference. Expanding the difference if useful gives an initial defect \(X(U_0)F(U_0)-F(U_0)O_0(U_0)\) and subsequent telescoping brackets \(O_0(U_{i-1})A(U_i)-A(U_i)O_0(U_i)\), with their full original matrix products.

For a gauge-dependent original odd source \(O\) instead, the mixed norm triangle inequality and \(M_\ell(0,O-O_0)=C_{O-O_0}(0)+C_{O-O_0}(\ell)\le2C_{O-O_0}(0)\) give a clean approximation criterion. Alternatively a positive midpoint floor for \(O_0\) transfers when the square root of the equal-time distance \(C_{O-O_0}(0)\) is smaller than the square root of that floor, by the polarized midpoint Gram triangle inequality. Neither such a thermal approximation on the tuned trajectory nor a small path bound has been shown.
