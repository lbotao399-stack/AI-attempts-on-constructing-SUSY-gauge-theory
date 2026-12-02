# Signed complement in the marked Pfaffian cluster expansion

As in WARD_MULTI_HALO_PARITY_PATHS, order the skew matrix by clusters, with exactly two odd clusters \(a,b\); keep all original marks as real rows or combine their prescribed clusters. Expand the intercluster Grassmann edge factors by singular modes. The parity graph forces \(a,b\) into the same occupied-edge connected component \(C\). Group by that component, writing \(\kappa_C\) for the coefficient from precisely connected configurations on \(C\). This gives
\[
\operatorname{Pf} S=\sum_{C\supset\{a,b\}}\kappa_C\,\operatorname{Pf}(S_{C^c}).
\]
Every outside cluster has even dimension, so moving whole clusters to regroup the exterior introduces no sign. This preserves the full signed complement exactly, including zeros, instead of an extensive positive majorant for the vacuum.

With \(b_{ij}=\|B_{ij}\|_*\), the occupied configurations may be overcounted by their spanning trees. Each forced edge costs at most \(b_e\) relative to \(\prod_r(1+\sigma_{e,r})\), by \(1-\prod_r(1+\sigma_{e,r})^{-1}\le\sum_r\sigma_{e,r}\). Unrestricted on-site coefficients are bounded by the local envelopes \(E_i\). Hence
\[
|\kappa_C|\le e^{\sum_{e\subset C}b_e}\prod_{i\in C}E_i\sum_{T\text{ tree on }C}\prod_{e\in T}b_e .
\]
For deterministic \(b_e\) majorants with row sum \(\sup_i\sum_j e^{\alpha d(i,j)}b_{ij}\le\rho\), any such tree pays \(e^{-\alpha d(a,b)}\). Summing weighted trees on \(n\) vertices costs at most \(n^{n-2}\rho^{n-1}/(n-2)!\) by labeling \(a,b=1,2\), dropping the fixed second label during walk summation, and then removing distinct-label restrictions. The bulk factor is at most \(e^{n\rho/2}\). Thus an integrated removed-cluster estimate \(\int\prod_{i\in C}E_i|\operatorname{Pf}S_{C^c}|\le M \lambda^n\) would yield metric decay if \(e\lambda e^{\rho/2}\rho<1\), with any retained regulator scalar/marks included in the integration law. The missing bound must be at the original physical current scale.

Pointwise mixing does not supply that bound. One even block with native Pfaffian \(\delta\) and two singleton marks attached to different vertices with cross coupling \(\varepsilon\) has bordered Pfaffian \(-\varepsilon^2\) in the natural order, independently of \(\delta\). A ratio against \(|\operatorname{Pf}S_{\rm native}|\) can diverge at any fixed arbitrarily small \(\varepsilon\).
