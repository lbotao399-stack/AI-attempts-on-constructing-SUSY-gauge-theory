# Actual normalized first-block Gram receiver from local weighted bare gradient and real path deformation

Frozen 2026-12-30 23:51 UTC. Direct follow-up to actual local weighted square-root gradient. One literal first upper step N→N−1 (or any actual level with a supplied native low gradient), original scalar m-fold path column, not all-depth T_j/B_j. Source Original Fixed orders2defd13 §1, Spin history74bd292 §4, Repair675aca93 §§2–3 and Integrand raw-tree version.

Write normalized actual one-step C=√L S, stripping the actual scalar e^{z/2} L^-1/2 only. Each output row at coarse root y is
       Cψ(y)=L² Σ_{paths γ from root y to fine x} p_γ U_γ^{comp} ψ(x),
with nonnegative scalar p_γ, row sum 1, fine-endpoint column sum L^-4 after summing all roots/path choices (actual box convolution), actual compatible V_f parallel transports and real AP signs. Thus exact variance identity in counting Hilbert metric:
 ||ψ||²−||Cψ||² =
 L^4/2 Σ_y Σ_{γ,γ'} p_γ p_γ' ||U_γ^{comp}ψ(x_γ)−U_γ'^comp ψ(x_γ')||².
Each difference bounded by twice sum of differences to ψ(y) in the SAME physical fine root frame. Along one path length≤2m(L−1), unitary telescoping and finite Cauchy give
 ||U_γ^{comp}ψ(x)−ψ(y)||² ≤ lenγ Σ_{actual traversed e=(u,v)} ||ψ(u)−T_e^{comp}ψ(v)||².
On each edge use
 ||ψ(u)−T_e^{comp}ψ(v)||²≤2||ψ(u)−T_e^{raw}ψ(v)||²+2||T_e^{comp}−T_e^{raw}||²||ψ(v)||².
All paths, root/path weights, and AP signs are original. Sum traversed edge charges: each root can reach only O_L(1) edges, each edge read by at most O_L(1) roots, row path weights sum1. Hence with C_L fixed plateau,
  ||ψ||²−||Cψ||² ≤ C_L [Σ_μ||(1−T_μ^{raw})ψ||² + ⟨ψ, V_def ψ⟩],
where V_def diagonal sum of actual raw-to-compatible link chord differences squared on incident edges (with bounded local multiplicity; exact tree undo so both maps in same raw physical frame). The actual total wave multiplier restored if desired; no new fitted scalar.

For actual bare low E_c≤b, preceding local weighted gradient gives compressed quadratic form
   E (I−C†C) E ≤ C_L E (Ṽ_U + V_def) E + C_L b E.
Thus if actual local defect compression on a specified true low/zero proof subspace has norm ≤ε, the first normalized Gram lower is ≥(1−C_L(ε+b))I on that subspace. Trace version holds without min assumption. For regular Repair(3) actual links with identity clipping, V_def=0 there; otherwise it is bounded by a genuine local failed stencil indicator times fixed constant. This is not an independently smoothed bare field.

Precise scope: a small unweighted fraction of bad sites or average plaquette action does NOT imply the needed compressed weighted potential bound; an adaptive low mode may concentrate where that fraction sits. For arbitrary long prefix, telescoping these one-step deficits on transported low vectors needs actual renewal of their covariant gradient relative to current fields, not reuse bare D eigenvalue at all levels. Existing D01 short-prefix high gap works under true complete good chart and finite radius; no all-depth extension inferred. This receiver identifies the exact mode-weighted physical donor rather than using global collar cap as near-flat.
