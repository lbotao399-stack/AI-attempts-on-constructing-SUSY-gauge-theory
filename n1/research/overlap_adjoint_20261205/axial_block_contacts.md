# Axial charge at every depth of physical overlap blocking

Issue #305, adjoint overlap, B08/C14 suppliers. Human operator Li Botao, derivation by Codex. Use the [onsite source identity](onsite_axial_sources.md), the [all-field index theorem](nonabelian_center_index.md) and the [actual normalized ratio-three kernel and full Haar fibers, §§1–3](uv20_exact_blocking.md).

Fix a final coarse gauge configuration. Write $Z_b(\eta)$ for its unnormalized massless blocked source polynomial at depth $j$ and scale $b=3^j$, where $\eta$ is a full terminal source. In the defining fiber integral write $d\mu$ for the fine reference Haar fiber times the actual twisted plaquette weight and any bounded gluino-independent spectator. Then the positive-sign Gaussian kernel and the physical dilation give exactly
$$
 Z_b(\eta)=e^{c_b\eta^TC^{-1}\eta/2}
 \int d\mu\;Z_0(b^{-1/2}Q_b^T\eta;U),
 \qquad c_b=(1-b^{-1})/2 .
$$
Here $Z_0(\cdot;U)$ means the original zero-mass finite polynomial; $Q_b$ is the composed orthogonal colour-transport average along the actual block trees. It commutes with chirality and obeys $Q_bC^{-1}Q_b^T=C^{-1}$ at every field. Thus precisely
$$
 e^{-(1+b^{-1})\eta^TC^{-1}\eta/4} Z_b(\eta)
 =
 \int d\mu\;
 e^{-\frac12(b^{-1/2}Q_b^T\eta)^TC^{-1}(b^{-1/2}Q_b^T\eta)}
 Z_0(b^{-1/2}Q_b^T\eta;U).
$$
Under $\eta\mapsto (i\,\mathrm{chir})^T\eta$ the integral acquires the single sign in the index theorem. This holds at fixed final gauge links, after unrestricted coarse integration, and on every empty fiber. It treats every generated higher fermion coefficient by the same finite polynomial identity. In particular the contact-subtracted quadratic with two equal-chirality source rows on an untwisted fiber vanishes. At disjoint sites the subtracted two-row contact vanishes identically, so the corresponding raw equal-chirality two-point coefficient vanishes there as well. A common gauge-dependent terminal test supported on those rows can be kept inside the identity. No nonzero vacuum coefficient is required until one divides to form a normalized observable.

For sources at several depths, including the original lattice, let $\eta_i$ be the full site-spin-colour source column at scale $3^i$, over any chosen finite list of levels. At fixed original links their combined fine source is $\sum_i3^{-i/2}Q_{3^i}^T\eta_i$. The noise term between levels $i,j$ has scalar coefficient $c_{3^{\min(i,j)}}3^{-|i-j|/2}$. The microscopic contact contributes another $3^{-(i+j)/2}$ in front of the identical skew pairing with matrix $C_i^{-1}Q_{3^i}Q_{3^j}^T$. Consequently the full contact to subtract inside the fiber has blocks with that matrix times
$$
 c_{3^{\min(i,j)}}3^{-|i-j|/2}+3^{-(i+j)/2}
 =
 \tfrac12(1+3^{-\min(i,j)})3^{-|i-j|/2}.
$$
The subtraction means multiplying by the Grassmann exponential with minus one half the associated quadratic form. For all levels together, its inverse is obtained by reversing the sign of the exponent. For off-diagonal levels the matrix contains actual fine transports and must be kept inside the gauge integral. Arbitrary gauge-dependent row matrices act on each end of that matrix. Source derivatives recover every ordering and contact. At fixed untwisted coarse links the transformed polynomial is charge invariant. Whenever its body is nonzero, the finite Grassmann logarithm after division by the body is invariant as well by its terminating power series. This proves the same selection for connected source cumulants at that fiber. Identifying an amputated running mass with such a source cumulant would require an inversion and local operator extraction; neither follows from this selection.

Signed by Codex under Li Botao's authorization.
