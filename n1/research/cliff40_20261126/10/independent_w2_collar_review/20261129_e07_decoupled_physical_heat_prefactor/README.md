# Exponential gauge-physical heat HS prefactor in a decoupled plaquette limit

Pins: source e07_AP_G1_true_singlet_band/README.md SHA256 b7c314b2a2a3b413b69e2be1b70fffd38acbda85f287b88b397fed101bad0d55 supplies physical trace and 108 disjoint N6 xy cycles. Native normalized Wilson kernel e07_AP_G1_full_Gauss_static_and_graph/README.md SHA256 1a3216a5227def765b43f16810d75dcc4bdfee2c5667a1ebbd6fdf5ab47510cf. The eigenvalue proof is the earlier heat-tail derivation SHA256 279dd737c389dcab8486edcf4d3a2819d1795a19ada86f85801fb0ab7236dfb8; eigen.py below is the same directed beta8 implementation. This is a sharp product-model obstruction, not a measurement or an inequality on the full interacting N6 partition.

Take actual checkerboard xy plaquettes on the six spatial torus layers (x+y even). There are 108 of them and 432 distinct edges: the selected plaquettes may share sites but never an edge. For arbitrary n≥0, χ_n(U_p) is invariant under local Gauss rotations of the original edge field around p. It has squared norm 1 as a function of these four independent normalized Haar links (plaquette holonomy is Haar), and distinct n are orthogonal. Tensor across disjoint edges, leave other edges angular constant, and use gauge-invariant Fock vacuum. Gauss is enforced before the construction, so no kinematic dimension or unconstrained edge-product trace is substituted. The subspace is invariant under the exact K: each selected edge carries n, so a plaquette χ_n has K eigenvalue q_n^4. The result also describes the exact physical product of decoupled four-edge cycles.

In the kinetic product limit (V=I), native chronology X=K, R=K^(5/2), H=K^5, physical Z=Tr K^6. Traces on the product subspace factor. Therefore
```
Tr H / Z = c_beta^m,
c_beta = [Σ_{n≥0} q_n^20]/[Σ_{n≥0} q_n^24] > 1.
```
The strict inequality follows termwise from q_0=1 and 0<q_n<1 for n>0; already retaining only n=0 and n=1 on every plaquette gives the corresponding strict product factor on that smaller invariant sector. Thus no volume-uniform bound on this raw-HS to physical-heat ratio can follow solely from one-link eigenvalues and Gauss invariance. This does not constrain more refined marked residual estimators or show e0 dominance in actual H.

A genuinely diagonal spatial Wilson variant on the decoupled product has one factor v(W_p)=exp[-α(1−ReTr W_p/2)], α>0, with one plaquette and scalar Fock vacuum per factor. Multiplication preserves the plaquette class-function space. There the corresponding local ratio is also >1, even without explicit diagonalization. For single-factor k=q_1^4, f=χ_1, v_min=e^(−2α), v_max=1, the scalar spectral Jensen bound gives ⟨f,X³f⟩≥(v_min k)^3, and K^(1/2)R=X³. Hence
```
(Tr H−Z)/Z ≥ (1−k) k^5 (v_min/v_max)^6 / Tr(K^6) > 0.
```
The actual local trace is finite by heat regularity and bounded V. Independent product factors raise 1 plus this (possibly small) bound to power m. This variant discards inter-plaquette Wilson factors and all coherent spatial-fermion hops: do not transfer the exponent to the full native interacting model.

At beta8, q_n is bracketed by rational Bessel sums and their positive geometric tails. For n≥N, q_(n+1)/q_n≤8/(2N+3) by the first-moment identity in the heat note, so power-sum tail is bounded by a geometric series. Exact check yields 1.01013186531<c_8<1.01013186533 and 2.97051477182<c_8^108<2.97051477184. Replay python3 -B -S packet/check.py; not native full-interaction validation.
