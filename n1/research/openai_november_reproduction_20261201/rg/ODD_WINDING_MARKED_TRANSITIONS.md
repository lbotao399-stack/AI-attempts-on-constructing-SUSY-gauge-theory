# Winding seam and the charged marked transition

For winding \(w\), let \(F_w=\operatorname{tr}_2 g_w\) be the fundamental trace of the based seam holonomy. The adjoint deficit \(D_w=3-\operatorname{tr}_3\operatorname{Ad}g_w=4-F_w^2\) is nonnegative. The center twist \(T_z\) conjugates \(F_w\) to \((-1)^{z\cdot w}F_w\); thus \(F_w\) maps sector \(e\) to \(e+(w\bmod2)\), but \(D_w\) preserves the sector. For positive transfer \(B\), sector projection \(P_e\) and \(Z_e=\operatorname{Tr}(P_e B^N)>0\),
\[
\mathbb E_e D_w=4-\|F_wP_eB^{N/2}\|_{\rm HS}^2/Z_e.
\]
The same deficit is \(-\partial_\lambda\log Z_e(\lambda)|_0\), where \(Z_e(\lambda)\) includes \(e^{-\lambda D_w}\) at a single cut and \(P_e\) is the Fourier projection of the twisted trace. Pure sector weights cannot replace this marked transition: on the eight-element center orbit of a flat holonomy with angle \(\phi\), take the regular orbit representation and \(B=bI\). All unmarked twists are independent of \(\phi\), but a unit winding has \(D_w=4\sin^2(\phi/2)\). This is a countermodel to inference from symmetry alone.

For the continuous-time nearest-neighbor bridge whose coordinate clocks split independently, the winding coordinates remain independent and symmetric after conditioning on return mod \(N\). Let \(A_i\) be single-cycle adjoint holonomies with rotation angles \(\theta_i\), and \(C_i=\mathbb E_w A_i^{w_i}\). Then \(\mathbb E_w D(R_w)=3-\operatorname{tr}\prod_i C_i\). Telescoping the product, using \(\|C_i\|\le1\) and \(1-\cos(n\theta)\le n^2(1-\cos\theta)\), gives
\[
\sum_i \Pr(w=\pm e_i)D(A_i)\ \le\ 
\mathbb E_w D(R_w)\ \le\
\sum_i \mathbb E[w_i^2]D(A_i),
\]
where \(\Pr(w=\pm e_i)\) counts both signs. The lower bound retains just those disjoint events. At times comparable to \(N^2\), the lattice local central limit estimate bounds these probabilities away from zero, and heat tails bound the winding second moments. Thus only three single-cycle adjoint deficit readouts are needed for this geometric step. No native estimate of those marked reads, or of the continuum odd norm, is proved.
