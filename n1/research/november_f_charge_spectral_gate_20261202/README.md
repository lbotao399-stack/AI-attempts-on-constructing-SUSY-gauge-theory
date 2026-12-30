# Infrared spectral gate for local supercurrent integrals

**Scope.** Wilson–Majorana, F02/F03/F04/F10 interface only. Main input 2bc49aaff6fcbe8e9540c05a3938772989327073. No points. This is a conditional theorem on one reconstructed Wilson physical vacuum representation and a counterexample to a weaker inference. It gives a specific Euclidean estimate to attack, not the missing estimate itself.

**November source.** At [chiral donor 986dd35e](https://github.com/yang-mills-group/OpenAI-chiral-20261115/tree/986dd35e0c0c930b90b0cd5886fb066ff7126be0), [SU5RelativisticTarget.lean, lines 95–132](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/SU5RelativisticTarget.lean#L95-L132) specifies positivity, cyclicity, locality, the translation projection-valued measure and future-cone support, and the stress Ward property. [SU5RelativisticProof.lean, lines 89–108](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/SU5RelativisticProof.lean#L89-L108) extracts these from the donor's OneTheory and its reconstruction. Neither declaration supplies a supercurrent or its soft spectral estimate. [PR #268](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/268) X4/X5 treats cutoff graded positivity/reconstruction inputs and records the continuum and charge gaps. [#103](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/103) treats a finite-cutoff, separated electric-current insertion and high flux; that does not supply the low-energy two-current bound below. This packet does not change either workstream.

[PR #276](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/276), head `085b5fa1c056d0ea136a8e2f5cc213beaa6a8c04`, already sets up co-scaled smearing, spacelike-collar commutator stabilization and conditional charge closure. Its (H-F2) assumes energy-weighted vacuum decay. The additional results here are a sharp spectral criterion equivalent to that single-charge decay, a separated Euclidean test for it, and quantitative free controls. The local-core argument below states the overlap and does not claim a second closure result, a product-domain theorem, or validation of #276's other hypotheses.

## A necessary and sufficient vacuum criterion for dilated time smearing

Assume a positive, graded-local, translation-covariant vacuum representation with joint spectrum in the closed future light cone, an odd current as an operator-valued tempered distribution, and its physical adjoint current on a common dense smeared-field domain. For each spin component use the positive tempered vacuum spectral measure ν of S^0Ω: for a test u, ||S^0(u)Ω||² = ∫|û(p)|² ν(dp), using the Fourier sign with positive energy. Equivalently, use a sum of these positive measures for all charge and conjugate components. Write E=p⁰. Then |p⃗|≤E.

For h,f smooth compactly supported, ∫h=1, ∫f≠0, set h_R(t)=h(t/R)/R and f_R(x)=f(x/R), R≥1. The cutoff integral Q_R=S^0(h_R f_R) obeys the exact identity

    ||Q_R Ω||² = R⁶ ∫ |ĥ(RE) f̂(R p⃗)|² ν(dp).                    (1)

The following are equivalent:

1. ν(E≤ε)=o(ε⁶) as ε↓0.
2. The left side of (1) tends to zero for one such profile pair, and consequently for all such pairs.
3. For one separated Euclidean profile g as below, F_g(τ)=o(τ⁻⁶) as τ→∞.

Proof of 1 ⇒ 2: split E≤1/R and dyadic shells 2ʲ/R<E≤2ʲ⁺¹/R. The kernel on a shell is bounded by C_N(1+2ʲ)⁻ᴺ. For E≤ε₀ the shell bound multiplied by R⁶ is at most C_N(1+2ʲ)⁻ᴺ ·2^{6(j+1)} times sup_{ε≤2ε₀} ε⁻⁶ν(E≤ε). Pick N>6; split the shells at ε₀ and use tempered polynomial growth plus rapid decay to bound the E≥ε₀ tail by arbitrarily high inverse powers of R. Shrink ε₀ after taking R large. If ν(E≤ε)≤C ε^(6+δ) for some δ>0, choose N>6+δ and this gives ||(1+H)^s Q_RΩ||=O(R^(-δ/2)) for any fixed s≥0. The additional factor (1+E)^(2s) is bounded at low energy and absorbed by the rapid-decay choice at high energy. The little-o assertion also holds in these energy norms.

Proof of 2 ⇒ 1: the two Fourier factors have nonzero values at the origin. For E≤c/R, both arguments lie in a small fixed neighbourhood of zero by the cone condition. Thus (1) is bounded below by c'R⁶ν(E≤c/R). The lower bound also excludes a nonzero invariant atom.

For 1 ⇔ 3 take g₀≥0 in C_c^∞((1,2)), and g_s≥0 smooth and compactly supported in space, both of integral 1. With physical reflection adjoint and the same current insertion, the reconstructed positive-time matrix element is

    F_g(τ) = ∫ exp(-τ E) |L g₀(E) ĝ_s(p⃗)|² ν(dp),
    Lg₀(E) = ∫₀^∞ exp(-t E) g₀(t) dt.

Equivalently this is the squared norm of the Euclidean current state after e^(-τH/2). The weight is bounded, continuous and bounded below on E≤c for small c. A lower bound on E≤1/τ and an upper bound on the same dyadic shells using exp(-2ʲ) give the equivalence, including the corresponding power estimate. This is a contact-free two-current supplier test, on a single prescribed physical Wilson history. It is not merely a one-current Ward matrix element.

## Local-domain consequence and boundary control

Use profiles f=1 on |x|≤a and supp h⊂(-b,b), with 0<b<a. Also assume a stable dense local-field core D_loc=span{AΩ} from a jointly graded-local polynomial family. Each A is energy tame on the core containing Q_RΩ and its conjugates: ||Av||≤C_A||(1+H)^s_A v||. The smeared currents are defined on that core and act there so all cited localities are meaningful. Assume the current is conserved as a Wightman operator-valued distribution on the core so the smearing difference can be written as spatial flux. Local Euclidean Ward contacts are fixed separately; this argument does not establish their charge normalization.

For large R and R', [Q_R-Q_R',A]_gr=0. First compare h_R with a fixed small-support normalized time profile at the same f_R. The difference of profiles is the time derivative of a compactly supported function G_R. Conservation gives the difference of charges as -∑ᵢ S^i(G_R ∂ᵢf_R), supported outside radius aR and within |t|≤bR+O(1). That support is spacelike to every fixed compact support of A for large R. The remaining difference uses the fixed time profile and f_R-f_R', which also vanishes on the common inner ball. This use of the fixed profile is a commutator comparison only, not a norm limit. It also proves independence for any two allowed profile pairs, and for fixed spacetime translates of the smearing.

Therefore (Q_R-Q_R')AΩ=(-1)^|A| A(Q_R-Q_R')Ω. The energy-weighted version of the vacuum bound proves norm convergence on D_loc and profile independence, including for the adjoint approximants. In the power case the bound on AΩ is C_A'(R^(-δ/2)+R'^(-δ/2)). The integrated flux between two admissible time profiles tends to zero on the same core by the exact flux decomposition and the same vacuum bound. The resulting core charge acts as zero on Ω. On a translation-stable core, covariance and cutoff-translate independence give U(a)Qψ=Q U(a)ψ. If physical finite-radius adjointness holds on the core, taking limits gives Q^sharp⊂Q* and closability because the core is dense. It does not identify the full closed domains or prove adjoint equality. This argument does not prove a uniform charge bound on an arbitrary finite-energy vector, convergence of charge products, normalization of the contact algebra, or the physically fixed vacuum energy.

## Exact obstruction to fixed-duration time smearing

Use a gapped free Majorana field λ of mass m>0 and the identically conserved improvement S^μ=∂_ν(γ^{μν}λ), γ^{μν}=[γ^μ,γ^ν]/2. On the usual free-field core it has zero local charge commutator for sufficiently large cutoffs, since S^0(h f_R)=-∑ᵢγ^{0i}λ(h∂ᵢf_R) lies on a spacelike shell for a fixed compact time profile. Let E_p=√(m²+|p⃗|²), use canonical equal-time normalization and sum the squared norms of all spin components. The positive-energy free spin projector has rank two and (γ⁰γ·p⃗)†(γ⁰γ·p⃗)=|p⃗|²I. Thus the norm squared sum is

    2 R⁶ ∫ |p⃗|² |f̂(R p⃗)|² |ĥ(E_p)|² d³p⃗/(2π)³ .

For fixed compact h with ĥ(m)≠0, substitute k=R p⃗ and apply dominated convergence: after division by R it tends to 2|ĥ(m)|²∫|k|²|f̂(k)|² d³k/(2π)³>0. The operators therefore fail to converge on Ω even with a gap, exact conservation and zero local action. Using h_R instead makes this contribution tend to zero by the spectral criterion. This is a free-field negative control to a logical implication, not a counterexample to the Wilson construction.

**Next physical test.** Prove or falsify τ⁶F_g(τ)→0 for the separated physical, renormalized Wilson supercurrent and its adjoint components on the same continuum and volume hierarchy. The massless spectral sector and any zero-energy atom must be checked rather than excluded by assertion. Retain the original current normalization. The catalogue dependencies D09, D12, E09 and E11 and the core/physical suppliers are open; F01–F10 and the score are unchanged.



## Free gapless calibration of the proposed spectral supplier

This is a physically positive reference check and no transfer claim. In the free linearized SU(2) theory use three canonically normalized Maxwell fields and three Majorana fields, and fix the unscaled spinor current convention

    J^0 = Σ_a Γ(F^a) γ^0 λ^a,     Γ(F)=½ Σ_μν γ^{μν} F_μν,

with Minkowski signature (+---), γ^{μν}=[γ^μ,γ^ν]/2, and the sum of the four spin-component vacuum norms (no additional conjugate-current sum). Wick order the single composite, which has no same-species contraction. For a photon of null momentum k=(r,k⃗), r=|k⃗|, and real physical transverse polarization e=(0,e⃗), Γ gives i slash(k) slash(e) up to the mode convention. For a gluino with ℓ^0=s=|ℓ⃗| the equal-time canonical spin sum is a positive rank-two projector Π(ℓ⃗), with angular average I/2. At fixed r and s, integrating over the gluino direction under a total-energy cutoff is independent of photon polarization and direction. For each of the two unit photon polarizations,

    (1/2) tr[(slash(k) slash(e) γ^0)†(slash(k) slash(e) γ^0)] = 4r².

Here slash(e) and γ^0 are unitary in the spin matrix norm and tr(slash(k)†slash(k))=8r². The photon measure is d³k⃗/(2r(2π)³); the gluino measure is d³ℓ⃗/(2π)³ because its equal-time spin projector already contains the 1/(2s). The vacuum vector is a photon–gluino pair and the total energy is r+s. Orthogonal adjoint colors, the two transverse polarizations, and angular integration yield

    ν_J(E≤ε) = (3/π⁴)∫_(r+s≤ε) r³s² dr ds = ε⁷/(140π⁴),
    ∫ exp(-τE) ν_J(dp) = 36/(π⁴ τ⁷).

For normalized g₀,g_s as above, replacing the final integral by F_g(τ) gives the same leading coefficient as τ→∞, by rescaling r,s and dominated convergence. The positive spectral threshold is thus met with δ=1 in this free gapless check. It uses the full temporal spinor and no gauge-longitudinal polarizations. It does not identify a normalization constant of the interacting Wilson current, give a finite-spacing bound, or control the large-distance interacting correlator. As a conservation check, J^μ's two-particle matrix element contracted with (k+ℓ)_μ vanishes: the slash(ℓ) term annihilates the gluino state, and slash(k) slash(e) slash(k)=0. The Clifford and rational prefactors were checked in exact integer arithmetic using the script below. No Lean proof is claimed.

~~~js
// Gaussian-integer Clifford replay, no third-party dependencies.
const C=(r=0,i=0)=>[r,i], add=([a,b],[c,d])=>[a+c,b+d];
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], conj=([r,i])=>[r,-i];
const sum=xs=>xs.reduce(add,C()), sc=(a,n)=>a.map(r=>r.map(([x,y])=>C(n*x,n*y)));
const mat=f=>Array.from({length:4},(_,i)=>Array.from({length:4},(_,j)=>f(i,j)));
const Id=mat((i,j)=>C(+(i===j))), plus=(a,b)=>mat((i,j)=>add(a[i][j],b[i][j]));
const dot=(a,b)=>mat((i,j)=>sum(a[i].map((x,k)=>mul(x,b[k][j]))));
const dagger=a=>mat((i,j)=>conj(a[j][i])), trace=a=>sum(a.map((x,j)=>x[j]));
const sig=[[[C(),C(1)],[C(1),C()]],[[C(),C(0,-1)],[C(0,1),C()]],
 [[C(1),C()],[C(),C(-1)]]];
const g=[mat((i,j)=>C(i===j?(i<2?1:-1):0)),...sig.map(s=>mat((i,j)=>
 (i<2)===(j<2)?C():i<2?s[i][j-2]:mul(C(-1),s[i-2][j])))];
const check=(a,b)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error("exact matrix check")};
const zero=mat(()=>C());
for(let i=0;i<4;i++)for(let j=0;j<4;j++)
 check(plus(dot(g[i],g[j]),dot(g[j],g[i])),sc(Id,i===j?(i===0?2:-2):0));
for(let j=1;j<4;j++)for(const s of [-1,1])for(let e=1;e<4;e++)if(e!==j){
 const k=plus(g[0],sc(g[j],s)), G=dot(k,g[e]), P=dot(G,g[0]);
 check(dot(G,k),zero); // k part of conservation; the other term is the free spinor equation.
 check(trace(dot(dagger(P),P)),C(8));
 const al=dot(g[0],g[j]), p1=plus(Id,al),p2=plus(Id,sc(al,-1));
 check(plus(p1,p2),sc(Id,2)); // these are twice the two antipodal spin projectors.
 check(add(trace(dot(p1,dot(dagger(P),P))),trace(dot(p2,dot(dagger(P),P)))),C(16));
}
// Radial integrals: polys 3!2!/7!, 24 spin/color/polarization,
// angular phase-space normalization 1/(8 pi^4).
if(24n*6n*2n*140n!==8n*5040n)throw Error("integrated spectral coefficient");
if(24n*6n*2n!==36n*8n)throw Error("Laplace coefficient");
~~~


## Independent AI scope review

A separate ChatGPT integration pass checked the future-cone lower bound,
the Abelian and Tauberian dyadic estimates, the fact that the collar
uses a fixed-time profile only for commutators, and the signed
integration-by-parts flux. It independently replayed the integer
Clifford and phase-space prefactor checks. The proof transfers no soft
spectral bound to the interacting Wilson hierarchy and earns no score.
