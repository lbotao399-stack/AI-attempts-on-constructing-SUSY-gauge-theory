# Exact absolute normalization on two antipodal spatial gauge slices

OpenAI Codex, Wilson agent. Human operator Li Botao, 24 November 2026. Take the original thermal Wilson–Majorana model in $|m|\le1/2592$, even temporal period $N_t=2n$, $n\ge1$, and retain *all spatial gauge links* at two time slices separated by $n$. Integrate all other gauge and Majorana variables with the original signed Pfaffian. This two-slice gauge marginal divided by the signed physical partition $Z_m$ is a positive probability measure. Its total variation is exactly one throughout the signed transfer interval, in particular at the [physical first-block scalar candidate](../mass_root/physical_one_loop.md) on the even-period refinement. No rare-eigenvalue or curvature hypothesis enters this marginal statement.

Write $dU$ for product normalized spatial Haar on one time slice. In the [canonical positive thermal transfer](../../../stage35_followup_20261124/sources/wilson_source_compatibility.md) the kinematical Hilbert space is $L^2(dU;\mathcal F)$ with its full finite-dimensional Majorana Fock fiber $\mathcal F$. Let $P$ be the orthogonal projection onto the physical gauge-invariant subspace and $T_m$ the positive thermal transfer, extended by zero off that subspace after insertion of $P$. It is selfadjoint. The common gauge-convolution and hopping/canonical normalization factors cancel in normalized expectations. Since $\operatorname{Tr}T_m^{2n}$ is finite and positive, $T_m^n$ is Hilbert–Schmidt and has a matrix-valued Hilbert–Schmidt kernel $K_n(U,W)$ with

$$
 K_n(W,U)=K_n(U,W)^\dagger\quad\mathrm{a.e.},\qquad
 \int dU\,dW\,\|K_n(U,W)\|_{\rm HS}^2=\operatorname{Tr}T_m^{2n} . \tag{1}
$$

For bounded scalar gauge functions $f(U),h(W)$, the exact source-free transfer identity gives their normalized expectation as $\operatorname{Tr}[M_f T_m^n M_h T_m^n]/\operatorname{Tr}T_m^{2n}$; $M_f$ denotes multiplication. The identity holds first for functions separately gauge invariant at the two slices. For any functions, integrate the independent vertex rotations at each of the two slices on the physical path-integral side. On the transfer side the physical projections implement exactly these same two averages. Equivalently projecting the Hilbert–Schmidt kernel at both ends makes its squared norm invariant under the independent left and right endpoint gauge actions. Matrix multiplication of the two kernels and (1) therefore give the original normalized marginal density

$$
             d\mu_m(U,W)=\frac{\|K_n(U,W)\|_{\rm HS}^2}
                                  {\operatorname{Tr}T_m^{2n}}\,dU\,dW . \tag{2}
$$

Rectangles determine the joint measure on these finite products of compact groups. Equation (2) consequently applies to every bounded measurable *joint* spectator $F(U,W)$ without any projective tensor decomposition or sum of product-function norms. In particular $|\langle F\rangle_m|\le\|F\|_\infty$ and $\|\mu_m\|_{\rm TV}=1$.

The same boundary integration works for the original complete same-slice source maps already identified with decomposable, covariantly transforming Fock operators $O(U),Q(W)$ on the physical trace class. Keep the actual coincident Berezin source prescription and the fixed Euclidean ordering of the two slices. The source density is proportional, up to the fixed ordering sign, to $\operatorname{tr}_{\mathcal F}[O(U)K_n(U,W)Q(W)K_n(U,W)^\dagger]$. Schatten Cauchy–Schwarz bounds its pointwise modulus by $\|O(U)\|\,\|Q(W)\|\,\|K_n(U,W)\|_{\rm HS}^2$. Thus after multiplication by *any* bounded joint spectator it obeys

$$
 |\langle F O Q\rangle_m|\le\int |F(U,W)|\,\|O(U)\|\,\|Q(W)\|\,d\mu_m(U,W). \tag{3}
$$

For the canonical rows of [physical-resolution transfer (8)](../../../stage35_20261124/sources/physical_resolution_transfer_bound.md), the product norm in (3) is bounded by $(\sqrt{18145}/9)^r$ times the product of the fine row norms for total degree $r$. Both insertions may include their known same-time contact terms. Products of rows need to satisfy the physical source-map hypotheses at their slice. The positivity statement in (2) requires only the gauge marginal.

The absolute value in (2)–(3) is taken **after** all interior gauge and spinor variables have been integrated. The full average sign is a different quantity. Even positive selfadjoint transfer alone cannot yield positivity of arbitrary unequal-time joint cylinder densities: the real positive definite matrix with rows $(10,1,5),(1,10,-5),(5,-5,10)$ has leading principal minors $10,99,440$, but the weight of the ordered pair $(1,2)$ with gaps one and two is $T_{12}(T^2)_{21}=1(10+10-25)=-5$. This example concerns the inference from transfer positivity. The sign of the full Wilson gauge marginal at the candidate remains open.
