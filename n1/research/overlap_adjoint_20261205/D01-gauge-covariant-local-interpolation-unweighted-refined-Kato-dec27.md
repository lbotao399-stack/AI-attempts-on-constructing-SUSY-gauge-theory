# Local gauge-chart interpolation gives unweighted refined Kato for actual overlap low rows
Signed 947_breaking_scope, Dec27. Actual lattice construction on localized support; symbolic small collar, constants not yet fixed numerically.

For spinor ψ supported in a torus-lift patch, cover Z⁴ by bounded overlapping continuum charts indexed by lattice sites r with smooth scalar partition χ_r≥0, Σχ_r=1, support in fixed radius e.g. 2–3, uniformly bounded derivatives/overlap. In each chart choose coordinate-order gauge transports P_{r→v} from r to every vertex of cubes meeting chart support. Define continuous piecewise multilinear spinor ψ_r(t) interpolating P_{r→v}ψ_v in fixed spin/color frame at r on every such cube. This chart interpolation glues inside chart by shared vertex transports, requires no gauge potential smoothness. For any chart overlap, compare frames by fixed short transport between bases; each pair of reference paths differs by bounded number elementary plaquettes (fixed radius simply connected lattice box). Hence pointwise ||ψ_r−U_{rs}ψ_s|| ≤C f_near Σ_{v near t}|ψ_v|, where f_near sum of local plaquette norms. This yields same bound on differences of scalar u_r=|ψ_r|, no derivative of modulus difference required.

Inside each cube, ∂_μψ_r is multilinear convex average of oriented edge differences. Each edge difference equals P_{r→v}(T_μψ_v−ψ_v) plus O(f_near)|ψ_{v+μ}| due path swap. Pointwise Jensen, then Young with parameter δ∈(0,1), weighted by χ_r and sum r, gives
Σ_r∫χ_r Σμ|∂_μψ_r|² ≤(1+δ)Σμ||Bμψ||²+Cδ^-1 Σ_x f(x)² Σ_{y near x}|ψ_y|².
Leading coefficient1: after removing chart unitaries, each cube edge weight is same independent r; Σχ_r=1 restores it, and each lattice edge integrates total weight1 over all incident cubes. No chart overlap multiplicity in leading energy.

For Dirac defect, express ∂_μψ_r also as full multilinear vertex average of same edge difference (both endpoints share it). At lower endpoint use T_μψ−ψ = Sμψ+(Cμ−1)ψ; at upper endpoint, transporting the forward edge into its frame gives ψ−T_μ†ψ=Sμψ−(Cμ−1)ψ. Chart path swaps again O(f_near)ψ. Hence /∂ ψ_r differs from interpolated P_{r→v}Aψ_v by convex averages of second directional differences and local curvature×ψ. Weighted χ_r sum yields
Σ_r ∫χ_r |/∂ψ_r|² ≤ C(||Aψ||²+Σμ||(Cμ−1)ψ||²+W_{f²}(ψ))
≤C(λ²||ψ||²+ε W_f(ψ)),
using exact chiral low-row Dirac residual and second derivative estimates in prior notes. The fixed chart gauge uses ordinary flat derivative; error from nontrivial actual connection already included by path-swap curvature, not ignored.

For any ordinary differentiable spinor Ψ, exact refined Kato with Dirac defect:
|∇|Ψ|| ≤(√3/2)|∇Ψ|+(1/2)|/∂Ψ| (at Ψ≠0, a.e. otherwise). Proof: contraction C(v)=Σγμvμ, CC†=4I. Projection of radial dual vector (aμ Ψ/|Ψ|) onto ker C has norm √(3/4)|a| because ||Σ aμγμ Ψ||=|a| for real a; complementary part ≤|C(v)|/2. Thus weighted
Σ_r∫χ_r |∇u_r|² ≤(3/4+Cδ)Σ_r∫χ_r |∇ψ_r|²+Cδ^-1 Σ_r∫χ_r |/∂ψ_r|².

Glue scalar u=Σχ_r u_r, globally continuous compact supported (fixed enlargement). ∇u=Σχ_r∇u_r+Σ∇χ_r(u_r−u_{r0}) at each point with some overlapping r0. First energy Jensen, second controlled by value overlap bound above, using Young δ. Consequently
∫|∇u|² ≤(3/4+Cδ) Σμ||Bμψ||² + C δ^-1 (λ²||ψ||²+ε W_f(ψ)),
with fixed chart constants (if multiple Young factors enlarge δ powers conservatively; choose δ→0 slowly). This is actual unweighted refined Kato transfer at symbolic small collar, no singular division at ψ zeros.

L4 preservation: standard scalar vertex interpolation u_I≥u_r by triangle inequality on each cube. For each r, Jensen deficit Σ_v w_v|ψ_v|⁴−|ψ_r|⁴ ≤C Σ_{v,w} w_vw_w |P_vψ_v−P_wψ_w|²(|ψ_v|²+|ψ_w|²), vector norm fourth-power Hessian. Path differences reduce to ≤4 edge Bψ terms plus bounded plaquette path swaps. Then integrate and sum χ_r; each edge bounded multiplicity, error ≤C||ψ||_4²(Σμ||Bμψ||_4²+ε²||ψ||_4²). For u=Σχ_r u_r≤u_I, u_I⁴−u⁴≤4Σχ_r(u_I⁴−u_r⁴) (factor via a⁴−b⁴), hence same error. Prior discrete second derivative Sobolev controls Σ||Bψ||_4²≤C(λ²||ψ||²+ε W_f). Therefore ||u||_4²≥[1−C(λ²||ψ||²/||ψ||4²+ε||F||₂+ε²)]^1/2 ||ψ||_4². This lower uses no modulus derivative estimates.

Apply sharp R⁴ Sobolev to u. In regime ε→0, λ²||ψ||²/||ψ||4²→0, bounded local curvature action, choose δ→0 slower than defects to obtain
||ψ||_4² ≤ (√6/(8π))(3/4+o(1)) Σμ||Bμψ||².
Combine sharp leading clover curvature inequality (midpoint polarization removes linear shift loss) to infer ||F_clov^σ||₂≥8π/3−o(1), each localized chirality. Both opposite partners imply ∑plaquette |F|²≥128π²/9−o(1), Wilson action≥16π²/9, β exponent16/3; startup near-.75 gives nearly4, larger margin than ordinary Kato pair exponent2.25. Single localized chirality gives startup limiting exponent2, not strict; need weighted p=4/3 for 27/8 if only one local. This is a genuine discrete refined Kato route for two-sided localized birth, but fixed native cap (verify latest, original fundamental chord1/120/adjoint1/60) needs explicit constants and actual localized source geometry; no universal D01 closure. No grade.
