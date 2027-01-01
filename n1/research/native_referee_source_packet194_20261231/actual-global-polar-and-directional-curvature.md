# Quantitative actual global polar-to-naive gradient form, electric directional bound, and strong/weak curvature split

December 31, 2026. Actual admitted bare half-overlap Wilson kernel on 4D finite periodic gauge/AP spin lattice, no compact packet hypothesis, any spin-color vector ψ. Refines earlier conditional local sharp-action packet proof U13-B7-actual-overlap-polar-to-naive-low-packet-and-doubler-removal-dec31.md to quantitative global form retaining signed first-order spin curvature and only quadratic curvature polar/doubler error. The physical stochastic estimate below removes strong weighted curvature for diffuse adaptive vectors on original same law but not thermal weak curvature. No assertion D-low gives exponentially small raw kinetic energy. No score.

## 1. Weighted actual plaquette commutator norms

T_μ are actual covariant unitary shifts (AP seam sign included). ∇_μ=(T_μ−T_μ†)/2, W_μ=I−(T_μ+T_μ†)/2, Δ_μ=I−T_μ, W=Σ W_μ, Q=Σγ_μ∇_μ antiHermitian; X=W−I+Q. H=X†X, H'=XX† both actual uniform admitted gap γ_0>0 and norm≤C. Polar V=XH^-1/2 unitary, D=(I+V)/2. Let E=Σ||Δ_μψ||₂², d=||Dψ||₂. Use actual adjoint plaquette chord r_p=||Ad U_p−I|| (bounded, comparable to original fundamental chord on admitted collar). For j=1,2 define v_j(x)=Σ_{p at fixed radius around x} r_p^j and V_j(x)=Σ_y (1+dist(x,y))^-M v_j(y), fixed large M>8. Normalize harmless constants; summable uniform periodic convolution, V₂≤C V₁. Let b_j=<ψ,V_jψ>. Directional v_{1,el} uses only plaquettes (4,i), enlarged support identical. Exact elementary commutator [T_μ^{±1},T_ν^{±1}] is unitary translated local plaquette defect. Thus squared norm on φ bounded C Σ_x v₂(x)|φ_x|² and absolute quadratic form (with spin matrices) bounded C Σ_x v₁(x)|φ_x|² by fixed local endpoint enlargement. All finite shift sums/products with one such commutator preserve estimates (enlarge stencil). For any uniformly exponentially local kernel B with bound C_B e^-c dist, row CS plus convolution yields Σ_x V_j(x)|Bψ(x)|²≤C C_B² b_j (and same replacing V by v). Since convolution of polynomial weight with exponential bounded by constant times original polynomial weight, no iterated tail growth. Fixed shifts also preserve envelope.

Uniform resolvents R_t=(H+t)^-1,R'_t=(H'+t)^-1 have exponential bounds C/(γ_0+t)e^-c dist by geometric finite-range Neumann, V exponential likewise. H'−H=−2[W,Q] finite true plaquette commutators. Exact square-root identity
 [V,√H]=(√H'−√H)V=(1/π)∫_0∞ t^1/2 R'_t(H'−H) R_t V dt
gives ||[V,√H]ψ||≤C√b₂ by the weighted bound and integrability t^1/2/(γ_0+t)^2. Exact 2Q=X−X†=√H(V−V†)+[V,√H], normality of D gives ||(V−V†)ψ||≤4d. Therefore
 ||Qψ||²≤C(d²+b₂).
No first-order curvature term in this POLAR error.

## 2. Quantitative Wilson doubler removal on global admitted field

Exact naive Dirac square for any φ:
 ||Qφ||²=Σ_ν||∇_νφ||²−Σ_{μ<ν}<φ,γ_μγ_ν[∇_μ,∇_ν]φ>.
For φ=∇_μψ, Qφ=∇_μ Qψ+[Q,∇_μ]ψ, second commutator finite actual plaquette error with norm≤C√b₂. Thus
 Σ_{μ,ν}||∇_ν∇_μψ||² ≤ C(d²+b₂)+CΣ_{μ,x}v₁(x)|∇_μψ(x)|².
Cauchy on last term: Σ v₁|∇ψ|²≤(Σ v₁²|∇ψ|²)^1/2 ||∇ψ||≤C √b₂ √E, since finite stencil v₁²≤C v₂ and |∇_μψ(x)|² bounded by sum of shifted |ψ|². Consequently centered second differences squared ≤C(d²+b₂+√b₂√E). This avoids treating the derivative curvature term as an unweighted max cap times E.

Set L=W+√H−I. Exact Lψ=Qψ+2√H D†ψ, hence ||Lψ||≤C(d+√b₂). Choose fixed smooth real χ on W spectrum [0,2], supported w≥5/4 and identically1 for w≥3/2. C_μ=χ(W_μ) smooth periodic Fourier function of single T_μ, coefficients rapidly decaying. For finite-range W or H, [H,T_μ^n] (and W) is sum of |n| translates of finite [H,T_μ] containing true plaquette commutators. Shift of v₂ by length |n| bounded by C(1+|n|)^M V₂, so weighted ψ norm of [H,T_μ^n] bounded C|n|(1+|n|)^{M/2}√b₂. All fixed Fourier moments finite; hence ||[H,C_μ]ψ|| and ||[W,C_μ]ψ||≤C√b₂. For square root, use exact [√H,C]=(1/π)∫t^1/2 R_t[H,C]R_t dt; same weighted bound on R_t ψ, integrable. Thus ||[L,C_μ]ψ||≤C√b₂ globally, no compact truncation or global weak max needed.

On range C_μ, W≥W_μ≥5/4 and √H≥√γ_0, so <C_μψ,L C_μψ>≥(1/4+√γ_0)||C_μψ||². Apply commutator/L bounds to conclude ||C_μψ||≤C(d+√b₂). Exact scalar inequality w²≤4(2w−w²)²+4χ(w)² on [0,2], and 2W_μ−W_μ²=−∇_μ², now yield
 Σ_μ ||W_μψ||² ≤ C(d²+b₂+√b₂√E).
All statements valid with complex spin-color ψ and AP shifts. No arbitrary nonadmitted perturbation.

## 3. Signed first-order curvature and electric full directional split

Define exact REAL naive spin curvature form B(ψ)=Σ_{μ<ν}<ψ,γ_μγ_ν[∇_μ,∇_ν]ψ>. It is real by Hermiticity, sign in naive square above. Exact E=Σ||∇_μψ||²+Σ||W_μψ||² gives
 E ≤ B(ψ)+C(d²+b₂+√b₂√E).
Young absorbs last term:
 E ≤ 2B(ψ)+C'(d²+b₂) ≤ C''(d²+b₁+b₂).
The first version retains actual signed linear curvature and only quadratic polar/doubler error; second is crude unsigned thermal bound.

Temporal directional version: Q=Q_sp+γ4∇4, its cross square term is exactly −B_el(ψ)=−Σ_i<ψ,γ4γ_i[∇4,∇i]ψ> (orient index accordingly). Since ||Q_spψ||²≥0,
 ||∇4ψ||²≤||Qψ||²+B_el(ψ).
Add W4² correction:
 E4:=||Δ4ψ||²≤B_el(ψ)+C(d²+b₂+√b₂√E),
 with B_el≤C b_{1,el}. This is genuinely electric-first-order, other directions appear only in quadratic polar/doubler and total kinetic factor. It does not assert B or B_el nonnegative independent of ψ. These exact inequalities isolate physical defect needed for nearparallel class; no false cancellation.

## 4. Original same-law diffuse strong/weak split with actual probability

At fixed original physical period and selected plateau, let η_N=N^-ε for small fixed ε>0 satisfying η_N≫actual strong 8t_N and β_N η_N²≫logρ^-1 (e.g. 1−2ε>θ/2 on canonical residual). Split actual plaquette r_p above/below η_N. Actual source65 deterministic single-face strong tilt yields P_m(r_p>η_N)≤C exp(−c β_N η_N²), uniformly p (adjoint/fundamental comparable). Therefore expected strong face fraction ≤C exp(−c β_N η_N²), actual physical probability, no union over a^-4 sites. Markov yields event of strong fraction≤exp(−c'β_N η_N²) except probability of same form; beats any fixed inverseρ but generally NOT inverse powers of a. Convolution V_j^str has uniformly bounded sup and ℓ1 sum≤C #strong faces. Hence on that event for ANY adaptive normalized diffuse vector with Σ_x||ψ(x)||⁴≤H_N/n⁴, H_N=exp(o(logρ^-1)), CS yields
 b_j^str≤||V_j^str||₂ ||ψ||₄²≤C √H_N sqrt(strong fraction).
This is superrapid relative ρ, uniformly over all such vectors, no entropy or conditional independence. Signed curvature B_str likewise absolute ≤C b₁^str by actual commutator split (each true plaquette separately). Weak V₂≤C η_N² and weak V₁≤Cη_N uniformly. Hence for every such actual diffuse native low vector ||Dψ||≤u,
 E ≤2 B_weak(ψ)+C(u²+η_N²+superrapid),
 E4≤B_el,weak(ψ)+C(u²+η_N²+η_N√E+superrapid).
Original old F_I fixed transported pointwise inverseρ cap can multiply exceptional fraction event and still vanish. Strong weighted curvature removal is not physical a² scale, and thermal weak η_N is polynomial, much larger than ρ^γ. In particular even local U13 contractible-holonomy kinetic class ∥∇ψ∥≤ρ^γ cannot be inferred.

Combined with that actual local-loop small-ball, any diffuse normalized native positive near-mass mode on the high-prob regular event which avoids the already-paid exponential-small raw kinetic class must have B_weak or quadratic curvature error large enough to compensate its kinetic energy. This is the correct remaining signed weak-curvature/nonlinear effective operator target. The unsigned thermal bound alone cannot yield exponentially small native kinetic energy; would contradict the observed exclusion of diffuse nearparallel vectors if all such native low modes existed. Need true fixed-field effective cancellation/renormalization or nonparallel residual pressure, not replacing η_N by physical a or ρ.