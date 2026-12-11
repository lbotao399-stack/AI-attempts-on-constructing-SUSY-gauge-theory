# Exterior terminal-visibility criterion for native overlap pressure

2026-12-11 12:12 UTC. This refines the scalar operator-norm sufficient criterion, retaining true quaternionic rank and mixed source visibility. No score change.

Use the same real gauge history, \(P=Q^\dagger Q\) for the actual terminal row, and \(D_m=D+m(I-D)\), \(0<m<1\). Let \(R_m=(I-D)D_m^{-1}\), a normal operator, and \(Y=Q|R_m|Q^\dagger\). The actual gauge and collar law at this physical mass is denoted \(\mathbb P_m\). The determinant lemma on every history gives
\[
 \frac{F(mI+sP)}{F(mI)}=
 |\det(I+s Q R_m Q^\dagger)|^{1/2},
\]
where \(F\) is the normalized Cayley pressure from the 11:42 checkpoint. Exact kernel directions have \(R_m=m^{-1}\) there; neither side deletes them. Require compatible Majorana source conventions when reading \(F\) as a true Pfaffian modulus. The inequality \(F(sP)\le F(mI+sP)\) is from same-history positive mass-profile order; if desired choose \(m+s\le1\) for a physical-profile interpretation.

The following deterministic improvement avoids paying the largest terminal visibility in every slot:
\[
 |\det(I+s Q R_m Q^\dagger)|\le \det(I+sY),\qquad s\ge0 .
\]
Indeed normality lets us write \(Q R_m Q^\dagger=B U B^\dagger\) with \(B=Q|R_m|^{1/2}\) and \(U\) unitary after extending the polar phase on its kernel. For each \(k\), exterior powers and Hilbert–Schmidt Hölder give
\[
 \big|\operatorname{Tr}\wedge^k(BUB^\dagger)\big|
    \le \|\wedge^k B\|_2^2
    =\operatorname{Tr}\wedge^k Y .
\]
Then expand the determinant in elementary coefficients. Thus it is the actual multiple-direction visibility of the terminal projector that matters, not a power of one maximal projected mode. In an actual quaternionic terminal row, \(Y\) commutes with the antiunitary Kramers structure and has doubled eigenvalues \(\nu_1,\nu_1,\ldots,\nu_{r/2},\nu_{r/2}\); the last square root reduces to \(\prod_{\ell}(1+s\nu_\ell)\), with no extra independent slots. Without that verified symmetry retain the complex determinant to the one-half power.

Consequently on the compatible positive vacuum orientation,
\[
 \frac{Z_{\rm term}(s)}{Z(0)}
 \le \frac{Z(m)}{Z(0)}
 \left[1+\sum_{k=1}^{r/2}s^k\,
                        \mathbb E_m e_k^{\mathbb H}(Y)\right].
\]
This is exact as a pointwise upper comparison before integration. At \(s\asymp N^{-1}\) it suffices to prove \(s^k\,\mathbb E_m e_k^{\mathbb H}(Y)=O(1)\) and the actual microscopic partition ratio bound, for fixed terminal rank. In particular a single visible quaternionic low direction does not inflate the \(k\)-fold coefficient for \(k>1\). One can expand the PSD filtered contributions using mixed exterior coefficients, with potentially different cutoff scales tested in each slot. A scalar inverse count alone does not imply these original marked expectations; source covariance, probability of coincident visible low directions, and the original microscopic normalization remain to be controlled. This comparison supplies neither the graded reflection sign nor B02 closure.
