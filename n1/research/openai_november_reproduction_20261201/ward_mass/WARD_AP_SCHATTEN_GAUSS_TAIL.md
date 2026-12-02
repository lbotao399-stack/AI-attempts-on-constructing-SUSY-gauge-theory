# AP signed slab tail and exact auxiliary Gauss trace

Fix any exact finite regulator readout expressible after gauge-polynomial truncation as Tr(J M₁K ⋯ M_tK), where J fixes AP sewing, M_j carry the complete mark/contact tensors, and K is the positive kinetic operator (identity on the finite cut Fock factor). On a common finite cut let P commute with K, and ~R replace each K by KP. Exact telescoping and Schatten Hölder give

    |R−~R| ≤ ||J|| (∏_j ||M_j||) t ||K(1−P)||_t ||K||_t^(t−1).

No positivity of a marked operator is required. Per term, arbitrary Schatten exponents with reciprocal sum one give alternatives, including directed marked slab/segment norms if those are available. The same bound applies on a gauge-invariant cut when the full slab product is represented therein. The denominator/operator factors cannot be replaced by kinetic error alone.

For a tensor kinetic K with link eigenvalues λ_n and positive finite cut Fock representation F_v at each vertex, the gauge-invariant Schatten power is

    Tr_G(K^p) = ∫ ∏_v dg_v χ_(F_v)(g_v) ∏_(e=vw) [Σ_n λ_n^p χ_n(g_v) χ_n(g_w)].

Project onto invariants by averaging the representation; use Peter–Weyl on each link, where incoming uses the dual character (identical for SU(2)). For each spin labeling the integrated coefficient is a tensor-product singlet multiplicity, nonnegative. Put z on every n>0 label to obtain Z_p(z). If P_s keeps at most s active links, then ||K(1−P_s)||_p^p ≤ z^(-s−1) Z_p(z) for z>1. This treats the auxiliary norm only; the actual signed AP trace still uses J and complete marks.

Separately, a one-sided positive gauge-weight approximation 1≤W/~W≤1/(1−ε) gives |E_W G−E_~W G|≤ε sqrt(Var_~W G)/(2sqrt(1−ε)), by covariance and maximizing relative variance of a variable in a fixed interval. To bound a marked ratio, apply this to G=F−q p and certify the actual denominator E_W p>0 separately. No native signed moments or required score gate are closed.
