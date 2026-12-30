# Geometric positive-mass interpolation: degree-independent endpoint coefficient cost
The #2154 fixed regulator uses reciprocal positive nodes m_j=1/(j+1) and therefore no volume-uniform bound follows merely from its polynomial continuity. A different exact finite interpolation can eliminate the degree-dependent coefficient cost, while retaining the same ORIGINAL raw gauge reference and actual fixed source.

For degree d and any a>0, 0<q<1 fixed, use m_j=a q^j, j=0,...,d, all positive distinct, a≤1. Exact Lagrange basis at zero is
ℓ_j(0)=∏_{k≠j}(-q^k)/(q^j-q^k).
Separate k<j: absolute factor 1/(1-q^{j-k}); k>j: q^{k-j}/(1-q^{k-j}). Hence
|ℓ_j(0)|=q^{(d-j)(d-j+1)/2}/[(∏_{h=1}^j(1-q^h))(∏_{h=1}^{d-j}(1-q^h))].
The infinite product c_q=∏_{h≥1}(1-q^h)>0 because ∑q^h<∞ and log(1-q^h)≥-2q^h eventually. Thus sum_j |ℓ_j(0)| ≤ c_q^-2 ∑_{r≥0} q^{r(r+1)/2} = C_q finite INDEPENDENT of degree d, a and regulator. This is endpoint interpolation, not extrapolation from a fixed positive interval: the smallest requested sea mass is a q^d.

At each original finite regulator r, use its actual positive massless denominator Z_r(0) and continuity of its actual vacuum polynomial. Choose a_r>0 deterministically from the original finite regulator such that for 0≤m≤a_r, (1/2) Z_r(0)≤ Z_r(m)≤ 2 Z_r(0). No observable, test or configuration enters this selection. Then for all actual mass-independent complete ordered undivided polynomial sources of degree≤d (including the fixed force-derivative mark specialization),
F_{r,qtest}(0)=Σ_j ℓ_j(0) Z_r(m_j)/Z_r(0) F_{r,qtest}(m_j), and
|F_{r,qtest}(0)|≤2 C_q max_j |F_{r,qtest}(m_j)|.
The same signed normalized linear formula applies jointly to finitely many source words and gauge-only bounded tests using the corresponding actual maximal degree, so any uniform absolute bound on these arbitrarily small positive nodes passes to zero with fixed constant.

This does NOT supply those uniform positive-node estimates. If a known estimate requires a lower sea mass or a critical scaling band, the last node a_r q^d with d∼n^4 is far outside it. Nor does the existential regulator-dependent a_r give an explicit physical mass schedule or a common continuum limit. The advantage is a genuinely degree-independent finite interpolation coefficient budget when the actual source bound extends to very small positive masses and one wants a finite set of node checks; it does not turn a critical-band result into a zero-sea result. No per-field vacuum inversion, no positivity of individual signed ℓ_j, no independent refit at any node.
