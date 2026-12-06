# AP holonomy test that removes the finite-volume floor of the screened stencil on certified histories

Keep the AP covariant Laplacian L, overlap, original p_W and site-diagonal W_- on the same gauge history. Write N=max side length of a comparable-side four-dimensional torus and V for its volume. At spatial site x let U_x be the ordered temporal adjoint holonomy including the AP sign once. The number η_x=min_{z∈spec U_x}dist(arg z,2πZ) is gauge invariant. For SU(2) adjoint holonomy with ordinary color angles 0, ±θ_x, it is dist(θ_x,π) for θ_x∈[0,π]. This matters: merely antiperiodic boundary conditions do not forbid resonance on an actual gauge field.

Suppose at least a fraction ρ of the spatial columns satisfy η_x≥η>0. With a unitary frame along one such column, its time differences are ordinary except for the end twist U_x. Diagonalizing the twist gives minimum temporal half-Laplacian multiplier \(2\sin^2(\eta/(2N_t))\), so the temporal energy is at least \(c\eta^2/N_t^2\) times squared norm. Summing over their full time columns, with G the resulting fraction-ρ subset of sites, proves ∑_G||F||²≤C N_t² E_t(F)/η² for every vector field.

For f(x)=||F(x)||, diamagnetism gives scalar ∑links |f(x)-f(y)|²≤E(F)=(F,LF). Let fbar be its scalar average. The periodic scalar Poincaré estimate gives ∑|f-fbar|²≤C N²E(F). Moreover ρV fbar²≤2∑_G f²+2∑_G|f-fbar|². Combining these and \(\sum f²=\sum|f-\bar f|²+V\bar f²\) gives
\[
  L\succeq \gamma\, I,\qquad \gamma=c\rho\eta^2/N^2
\]
with a dimensional c>0 (valid η≤π). No straightening across columns or statistical independence is required. The same deterministic inequality allows a field-dependent certified gap \(\gamma(H_{\rm gauge})=cN^{-2}\sup_{\eta\in[0,\pi]}\rho(\eta)\eta^2\).

The smooth complement reader from the curvature-return note is identically zero for 56v<γ and otherwise ≤C(v²+V⁻¹)Tr W_-. Sum the order-three physical stencil with dyadic weights. On each history the independent screened contribution is now bounded by
\[
  C\Big[u^2+V^{-1}\min\{1,(56u/\gamma)^3\}\Big]\operatorname{Tr}W_-,
\]
using unit factor when γ=0. Proof of the second term: include only j with \(56\,2^j u\ge\gamma\); their geometric tail \(\sum_{j\ge J}2^{-3j}\) is bounded by \((8/7)\min\{1,(56u/\gamma)^3\}\). For fixed ρ,η>0 the second term is O_{ρ,η}(u²) for all u because V is comparable to N⁴. In particular this removes the artificial log-squared floor at the prescribed \(u\sim N^{-2}/\log N\), **on the tested original sector**. No bound on the literal curvature return is asserted.

Optional integrated route: let \(Y=N^2\gamma\) and weight histories by \(d\nu\,\operatorname{Tr}W_-\), normalized by its mass if nonzero. A true same-anchor weighted tail \(\Pr(Y\le t)\le C_0 t^2\) for \(0<t\le1\) also removes the floor on the entire shell. Indeed for \(a=56uN^2\le1\), the contribution \(Y\le a\) is at most \(C_0a^2\), and on \(2^j a<Y\le2^{j+1}a\), the weight ≤\(2^{-3j}\) times probability ≤\(C a^2 2^{2j}\). Sum the geometric series and use \(V^{-1}a^2\lesssim u^2\). This pressure is a gauge-invariant holonomy criterion, not an assertion of independent columns or a consequence of the unweighted one-link Haar law. Pointwise existence of a single near-resonant flat history does not decide it.
