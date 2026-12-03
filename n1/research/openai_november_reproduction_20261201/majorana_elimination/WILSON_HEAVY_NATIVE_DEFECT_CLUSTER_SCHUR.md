# Endpoint defect clusters: exact good-block elimination with physical low-mode comparison

Fix one original heavy gauge history, \(m=-1/2,\ \beta=4\log N\), original AP seam. Use the site-diagonal bad-plaquette projection \(P=JJ^\dagger\), \(H=\gamma_5D\), \(G=H+iP\), and \(H^2\succeq I/8+W-60P\) of the [defect-only bordered endpoint](WILSON_HEAVY_DEFECT_ONLY_BORDERED_ENDPOINT.md). Thus \(\|G^{-1}\|\le512\), \(\|G\|\le C_H\), and its site blocks satisfy \(\|(G^{-1})_{xy}\|\le C e^{-\mu d(x,y)}\) uniformly in the volume and field. Set \(K=J^\dagger G^{-1}J\), \(M=I-iK\). The inverse identity \(K-K^\dagger=-2iKK^\dagger=-2iK^\dagger K\) implies \(U=I-2iK\) is unitary and \(M=(I+U)/2\) is a normal contraction. Via the original charge transpose relation, \(M\) is charge-self-dual on the projector range, and \(\mathcal C M\) is skew for the restricted charge form \(\mathcal C=J^\mathsf{T}C\gamma_5J\) in the site-oriented frame. Use the ordered bordered Pfaffian identity of [the native source reduction](heavy_patch_reduction.md); the regular vacuum phase supplier is unchanged.

## Cluster separation and exact elimination

Partition defect sites by connected components of the graph joining sites at distance at most \(R\). Let \(D=\operatorname{diag}(M_j)\) be the direct sum of individual cluster blocks and \(X=M-D\). Off-block entries connect distances \(>R\). In the four-torus the shell growth is at most \(C(1+r)^3\) (or use balls \(\le C(1+r)^4\)); summing the exponential entry bound in each row and column gives
\[
 \|X\|\le\eta_R=C_1e^{-\mu R/2}.
\]
There is no defect-count factor in this norm statement. For a threshold \(a>\eta_R\), select good clusters with \(\sigma_{\min}(M_j)\ge a\); the others are the resonant clusters. Their good block \(M_{\rm g}=D_{\rm g}+X_{\rm gg}\) is invertible with bound \((a-\eta_R)^{-1}\). Integrate the good skew block exactly by Gaussian congruence; on the remaining defect coordinates the Schur matrix, in the same convention, is
\[
 S=M_{\rm r}-X_{\rm rg}M_{\rm g}^{-1}X_{\rm gr},\quad
 \|S-M_{\rm r}\|\le \eta_R^2/(a-\eta_R).
\]
The actual marked border is transformed by the same congruence, not by a separate approximate contraction. For example for an ordered skew block \(\begin{pmatrix}B&L&F\\-L^\mathsf{T}&C&Q\\-F^\mathsf{T}&-Q^\mathsf{T}&D_s\end{pmatrix}\) with \(B\) the good block, the new blocks are \(C+L^\mathsf{T}B^{-1}L,\ Q+L^\mathsf{T}B^{-1}F,\ D_s+F^\mathsf{T}B^{-1}F\), multiplying the undivided retained Pfaffian by \(\operatorname{Pf}B\). Thus zeros in \(S\) cost no division by the physical vacuum or source. Distinct histories are reduced separately before the original Ward pairing.

On the all-good configurations, normalized to the same regular Pfaffian and cluster ordering, the ratio of the reduced Pfaffian to its diagonal-cluster product has the canonical log from \(D+uX,\ 0\le u\le1\). In particular
\[
 L=\frac12\sum_{n\ge2}\frac{(-1)^{n+1}}n\operatorname{Tr}(D^{-1}X)^n,\qquad
 |L|\le\frac{\|D^{-1}X\|_{\rm HS}^2}{4(1-\eta_R/a)}.
\]
The first trace vanishes because \(D^{-1}X\) has no diagonal cluster block. For higher powers use \(|\operatorname{Tr}B^n|\le\|B\|^{n-2}\|B\|_{\rm HS}^2\). The corresponding error in the ratio is at most \(e^{|L|}-1\). The log may be complex: neither individual reduced phases nor their real signs are obtained by taking moduli.

For source locality use the path pseudometric \(d_\star\) allowing zero-cost jumps within each cluster. Weight by \(e^{\alpha d_\star(\cdot,A)}\), with \(\alpha<\mu/4\); the weight commutes with each \(M_j\), and the weighted \(X\) has norm \(\le C e^{-\mu R/2}\) after increasing its prefactor. If \(a\) exceeds that weighted bound, the same inverse estimate shows the exact good block inverse has exponentially decaying cluster entries for \(d_\star\). With no resonant clusters the physical resolvent follows from the exact identity \(H^{-1}=G^{-1}+iG^{-1}J M^{-1}J^\dagger G^{-1}\), applying the weighted estimate on both common endpoint legs. If cluster diameters are at most \(D_{\max}\), then \(d_\star(x,y)\ge(d(x,y)-D_{\max})/(1+D_{\max}/R)\): a path need not revisit a cluster, and for \(k\) visited clusters its ordinary length \(\ell\) is at least \((k-1)R\) while \(d(x,y)\le\ell+kD_{\max}\).

## Resonance is comparable to actual soft modes, not to rank alone

Write \(n_{<r}(L)\) for the number of singular values of \(L\) below \(r\) with complex multiplicity. The exact relations
\[
 HG^{-1}J=JM,\qquad J^\dagger G^{-1}H=MJ^\dagger
\]
preserve both original endpoint geometry and normalization. Take the singular trial subspace of \(D\) below \(a\) (all clusters, with multiplicity). The injective map \(v\mapsto G^{-1}Jv\) transports it to physical singular Rayleigh quotients \(\|Hw\|/\|w\|<C_H(a+\eta_R)\), since \(\|G^{-1}Jv\|\ge\|v\|/C_H\). A block-localized trial has outside-\(L\)-collar norm \(\le C e^{-cL}\|v\|\) by the same site-block row/column bound. Conversely, a physical low singular subspace at \(\delta<1/\sqrt8\) satisfies \(\|J^\dagger w\|\ge \kappa(\delta)\|w\|\), with \(\kappa(\delta)=\sqrt{(1/8-\delta^2)/60}\), from the Wilson square. Its injective trial \(u=J^\dagger w\) obeys \(\|Du\|<(\eta_R+\|G^{-1}\|\delta/\kappa(\delta))\|u\|\). Min-max on both sides yields
\[
 n_{<a}(D)\le n_{<C_H(a+\eta_R)}(H),\qquad
 n_{<\delta}(H)\le n_{<\eta_R+\|G^{-1}\|\delta/\kappa(\delta)}(D).
\]
These count soft modes even in a resonance sector, as opposed to merely counting the number of defect sites.

## Why the signed endpoint does not follow

Even a uniformly invertible regular matrix and arbitrarily small intercluster coupling do not make the real oriented Pfaffian a product of signs associated to separately positive clusters. Consider \(H=\begin{pmatrix}\lambda&\varepsilon\\\varepsilon&\lambda\end{pmatrix}\otimes I_2\) in a two-cluster, Kramers-symmetric real model with charge \(I_2\otimes J_2\), \(J_2=\begin{pmatrix}0&1\\-1&0\end{pmatrix}\), and \(P=I_4\). \(G=H+iI\) has floor \(1\), but \(\operatorname{Pf}((I_2\otimes J_2)H)=\lambda^2-\varepsilon^2\) in the displayed order. For \(0<\lambda<\varepsilon\) the sign flips relative to the two uncoupled blocks even as \(\varepsilon\to0\). This is an algebraic obstruction, not a physical Wilson configuration. The validity of the exact good-block elimination does not bound the law of resonant clusters, nor the expectation of the complete signed original marked rows. Absolute regular-reference decay, whose exponent need not be the native current exponent, is not a Ward-current-relative error bound. No score credit.

## Optional charge-self-dual polar guard

Let \(U_j\) be the diagonal block of \(U=2M-I\). Exact unitarity gives \(U_j^\dagger U_j=I-\sum_{k\ne j}U_{kj}^\dagger U_{kj}\); the deviation from identity is at most \(4\eta_R^2\). If \(2\eta_R<1\), the polar factor \(V_j\) is unitary and differs from \(U_j\) by at most \(4\eta_R^2\). It is charge-self-dual, since the charge dual is an anti-automorphism and \((AA^\dagger)^{-1/2}A=A(A^\dagger A)^{-1/2}\) in the polar decomposition. Put \(V=\bigoplus_jV_j\), \(\varepsilon=\|U-V\|\le2\eta_R+4\eta_R^2\). For \(A_u=(1-u)V+uU\), exact endpoint unitarity gives \(A_u^\dagger A_u=I-u(1-u)(U-V)^\dagger(U-V)\). Therefore its polar unitary path differs from \(V\) by at most \(\varepsilon+\varepsilon^2/4\) for \(\varepsilon<1\). The sufficient clearance \(2a-4\eta_R^2>\varepsilon+\varepsilon^2/4\) ensures this path avoids eigenvalue \(-1\). It permits continuous reduced phase comparison to the block polar spectrum, without replacing the regular fieldwise physical phase anchor.


## Soft pairs in the original undivided source

If the block diagonal \(D\) has at least \(2k\) singular values below \(a\) with \(a+\eta_R<1\), Weyl's singular-value inequality puts at least \(2k\) singular values of \(M\) below \(a+\eta_R\). The charge-skew matrix \(\mathcal C M\) has paired singular values, with all at most one. In the regular Pfaffian units, the absolute vacuum is therefore bounded by \((a+\eta_R)^k\). A fixed ordered \(2p\)-pin cofactor has the bound \(C_p(a+\eta_R)^{(k-p)_+}\) times the product of original pin norms, in the same regular units. Indeed eliminate the regular Gaussian block first. The transported pin columns have norms bounded by a volume-independent constant times their original norms by the bound on \(G^{-1}\); their direct regular contractions obey the same bound. Expanding over these regular contractions leaves \(2j\le2p\) ordered reduced columns. In an orthonormal frame of their span the remaining principal skew compression loses at most \(2j\) low directions by subspace intersection, hence at most \(j\) of the suppressed complementary Pfaffian factors. Its norm is still at most one. Multiply by the columns' exterior volume and bound it by their norm product. There are only a number of terms depending on \(p\); this proof requires no division by the physical vacuum at zeros and introduces no defect-rank factor. The bound has not been compared to the actual signed Ward expectation after integrating over exteriors.
