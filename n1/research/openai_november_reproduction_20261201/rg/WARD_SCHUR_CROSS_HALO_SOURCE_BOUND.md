# Cross-halo cofactors without cluster inverses

A finite-range positive repaired gap alone does not bound the original mixed cofactor. On a skew chain of \(2L\) sites with strong bonds \(M_{2i,2i+1}=1\) and weak bonds \(M_{2i-1,2i}=t\in(0,1)\), unique matchings give Pfaffian \(t^L\) but endpoint mixed cofactor of magnitude one; the endpoint Schur hopping is \(t^L\) and the interior is gapped. This is not a physical Wilson configuration.

For an even two-cluster skew Schur matrix \(S=\left(\begin{smallmatrix}A&B\\-B^\mathsf T&D\end{smallmatrix}\right)\), a cofactor with one deletion in each cluster has a sum over odd numbers \(k\) of cross edges. Grouping matchings gives minors \(\det B_{I,J}\) paired with Pfaffians of \(A,D\) with their selected indices and the original marks omitted. Let \(E_A,E_D\) be the \(\ell^2\) norms of all these local marked Pfaffians, including their allowed even complements. Cauchy and the compound-matrix identity give
\[
 |\mathrm{cof}_{a,b}|\le E_A E_D
   [\sum_{k\ {\rm odd}}\|\Lambda^k B\|_{\rm HS}^2]^{1/2}
 \le E_A E_D\sqrt{e^{\|B\|_{\rm HS}^2}-1}.
\]
The final product follows by the elementary symmetric polynomials in the squared singular values of \(B\). This preserves all local resonances rather than dividing by \( \operatorname{Pf}A\operatorname{Pf}D\).

For a uniformly invertible skew repaired \(M_\tau\) with \(M=M_\tau+UJU^\mathsf T\), \(U\) the halo inclusion and \(J\) invertible on its span, the exact bordered matrix with diagonal blocks \(M_\tau,J^{-1},0\) and upper off-diagonal blocks \(U,F,0\) can be reduced in two orders. Eliminating \(J^{-1}\) yields the original marked Pfaffian times \(\operatorname{Pf}(J^{-1})\); eliminating \(M_\tau\) yields the marked halo matrix with vacuum \(J^{-1}+U^\mathsf T M_\tau^{-1} U\), halo/source \(U^\mathsf T M_\tau^{-1}F\) and source/source \(F^\mathsf T M_\tau^{-1}F\), times \(\operatorname{Pf}(M_\tau)\) up to the fixed block-order convention. This holds even at original zeros and never assumes the bare Dirichlet exterior invertible. For separated halos the repaired inverse supplies cross hopping decay; the all-minor envelopes still need actual current-normalized integration. No Ward sign follows.

The last exponential factor can be sharpened to \(\sqrt{\sinh(\|B\|_{\rm HS}^2)}\) by summing only odd elementary symmetric orders and using \(e_k(s^2)\le(\sum_i s_i^2)^k/k!\). The bordered sign identity was replayed on 150 exact integral fixtures.