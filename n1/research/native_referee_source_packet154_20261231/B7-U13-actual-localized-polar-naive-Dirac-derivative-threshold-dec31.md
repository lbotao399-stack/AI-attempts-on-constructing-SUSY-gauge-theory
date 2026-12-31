# Actual localized overlap-to-naive derivative receiver, dyadic-free finite range proof

Frozen December 31. Combines U13 proposed kinetic/doubler elimination with B7 exact local resolvent and support buffer. Conditional LOCALIZED packet theorem, not actual all-history nearzero concentration or coarse owner conversion. Assumptions: original admitted actual adjoint half-overlap D=(1+V)/2, X=W−1+A, T unitary covariant shifts/AP, H=X†X, H'=XX† have uniform positive gap γ>0 and uniform finite-range norm bound M. ψ true fine spinor supported in a lifted radius R→∞ ball (radii unit fine lattice), definite Weyl, with local plaquette log chord cap δ→0 and local total ∑r_p²≤C on enlarged ball of radius R+ℓ (plus fixed stencil margin), ℓ=R^ε, fixed 0<ε<1. Outside that buffer only actual global admissible cap and gap needed. Assume localized overlap defect ||Dψ||₂=o(||ψ||_{ell⁴}); compact support cutoff errors must be included before applying. Local curvature form V=Σ R_x|ψ_x|² with fixed stencil chord magnitudes. Original crude local weighted gradient inequality (U13 prior source) gives E=Σ||δ_μψ||²≤C(||Dψ||²+<ψ,Ṽψ>), where Ṽ exponential local chord convolution. With these assumptions E+V≤C||ψ||₄²: inside buffer local chord ℓ² bounded, outside convolution tail ≤C e^-cℓ||ψ||₂²; ||ψ||₂≤C R||ψ||₄ by support count dimension4. This is the sole use of crude kinetic constants; no sharp square-root lower required.

## 1. Actual resolvent locality uniformly in mass parameter, localized commutator

For t≥0, B_t=I−(H+t)/(M+t) selfadjoint finite range with norm≤q0=1−γ/M<1. Powers B_t^n have support within Cn steps, op norm≤q0^n; row or column absolute sum ≤C(1+n)² q0^n by Cauchy and 4d graph ball count (fixed spin/color). Neumann series (H+t)^-1=(M+t)^-1 Σ_n B_t^n gives uniform exponentially weighted row/column ℓ1, hence all ℓp operator norms ≤C/(t+γ), and separated supports dist ℓ off-diagonal ℓ2 norm≤C e^-cℓ/(t+γ) by Schur. Same H'. H^-1/2 via positive integral of resolvents t^-1/2, V=XH^-1/2 and √H=HH^-1/2 inherit uniform exp-local ℓp and tails. These are actual fixed-field finite-range estimates, independent volume, auxiliary history and low spectral rank.

Any fixed local shift commutator of actual T_μ^± is a bounded path times local adjoint holonomy difference; on a φ supported (or concentrated) inside buffer, local ℓ2 bound ≤C||r||_{ell⁴}||φ||_{ell⁴}≤C√δ||φ||₄ by bounded local ∑r² (cover enlargement fixed). Outside buffer its op norm uniformly bounded. In particular [W,A] finite sum of such terms, including fixed bounded shifts. When φ=(H+t)^-1 Vψ, split near S^(ℓ/2), far tail. True exp-local kernel composition yields

 ||[W,A] (H+t)^-1 Vψ||₂
   ≤ C/(t+γ) [√δ ||ψ||₄ + e^-cℓ||ψ||₂].

The same applies to bounded fixed extra shifts, with margin ℓ/2. Since H'−H=−2[W,A] exactly, positive square root resolvent formula

 √H'−√H=(1/π)∫_0^∞ t^{1/2}(H'+t)^-1(H'−H)(H+t)^-1 dt

integrates t^1/2/(t+γ)^2. Thus ||(√H'−√H)Vψ||₂ ≤ C(√δ+R e^-cℓ)||ψ||₄=o(||ψ||₄). Exact polar order identities

 2A=X−X†=√H(V−V†)+(√H'−√H)V,
 L=W+√H−1=√H(V+I)+(√H'−√H)V−A

hold as matrices, using V√H=√H'V. D normal gives ||(V−V†)ψ||≤4||Dψ||. Therefore both ||Aψ||₂ and ||Lψ||₂ are o(||ψ||₄).

## 2. Centered second derivative and actual doubler removal

Apply exact naive centered Weitzenbock to φ=∇_μψ, supported in S+fixed. Sum centered derivative energies bounded by ||Aφ||²+Cδ||φ||² since shift commutator op norms small on this support. A∇_μψ=∇_μ Aψ+[A,∇_μ]ψ, first bounded by ||Aψ|| and second ≤C√δ||ψ||₄ by local curvature ℓ4. Thus Σ_{μν}||∇_ν∇_μψ||²=o(||ψ||₄²), using E≤C||ψ||₄².

To exclude lattice doubler components where W_μ near2 but centered ∇ small, choose smooth real χ(w) on [0,2], zero for w≤1.25 and one for w≥1.5. As W_μ=1−(T_μ+T_μ†)/2, χ(W_μ)=Σ_n c_n T_μ^n with coefficients having all fixed polynomial moments (smooth periodic function χ(1−cosθ)). No exponential Fourier tail presumed. Split |n|≤ℓ/8 and long. For the short part, [W,T_μ^n] and [H,T_μ^n] telescope into |n| fixed local plaquette commutators with intermediate translations, all supports within ℓ/8 of starting packet. For H comm evaluated on (H+t)^-1 ψ use exp-local truncation at S^(ℓ/4) above. Local curvature ℓ4 bound yields C |n|/(t+γ)√δ ||ψ||₄ plus outside-buffer exp tail. Square-root commutator formula [√H,T^n]=(1/π)∫ t^{1/2}(H+t)^-1[H,T^n](H+t)^-1 dt up to fixed sign, so same small bound after integration. Sum |c_n| |n| finite. Long Fourier terms cost ≤C Σ_{|n|>ℓ/8}|c_n|·||ψ||₂ ≤C_M ℓ^-M R||ψ||₄=o(||ψ||₄), since ℓ=R^ε choose fixed sufficiently large M. Thus ||[L,χ(W_μ)]ψ||=o(||ψ||₄). This is why polynomial buffer rather than merely log R is needed for this smooth cutoff unless a different analytic cutoff proof.

On χ-range W≥W_μ≥1.25, √H≥√γ, so <χψ,Lχψ>≥c ||χψ||² with strict c>0. Therefore c||χψ||≤||χ Lψ||+||[L,χ]ψ||=o(||ψ||₄). For every ε'>0 scalar inequality on 0≤w≤2,
 w²≤ε' w+C_{ε'}(2w−w²)²+Cχ(w)²,
splitting near zero, compact middle away 2, and χ=1 high. Actual 2Wμ−Wμ²=−∇_μ², so spectral calculus with preceding small estimates and E bound yields limsup Σ||W_μψ||²/||ψ||₄²≤C ε'. Let ε' arbitrarily small after sequence, proving all W_mu derivative norms o(||ψ||₄). B7 actual mixed anticommutator form (§4 discrete anchor note) then yields Σ||δ_νδ_μψ||²=o(||ψ||₄²), including μ=ν by unitary identity.

## 3. Consequence: localized small-action threshold (conditional packet, not coverage)

All exact derivative hypotheses of B7-U13-actual-discrete-refined-Kato-local-anchor-interpolation-receiver-dec31.md §§1–3 now met for this localized packet. Thus sharp scalar interpolation gives ||ψ||₄²≤(3√6/(32π)+o(1)) E. Exact naive Weitzenbock on ψ uses Σ||∇_μψ||²=E−Σ||W_μψ||²=E−o(||ψ||₄²). Main centered curvature commutator is actual signed four-plaquette angular Lie average at each site, as B7 discrete note §4: replace transported endpoint by anchor with quadratic form error O√δ(E+V), replace holonomy−I by local log error OδV, Jensen ∑ averaged curvature squared≤actual local ∑ plaquette log² (≤(8+o)∑ Wilson E). For definite adjoint Weyl, U13 exact spin1 curvature norm constant √(8/3) relative ∑_{μ<ν}|Fμν|². Hence ||Aψ||²=o(||ψ||₄²) and sharp main term yield
 E≤√(8/3) ||F||₂ ||ψ||₄²+o(||ψ||₄²).
Combining implies ||F||₂²≥ (64π²/9)-o(1), so true Wilson local energy ∑ E_p≥8π²/9−o(1), exceeding 32π²/45 action threshold used in our large-action atlas.

This is a conditional actual lattice packet theorem, not a proof existence/localization of packets on all underlying histories. It assumes δ→0 in enlarged support, approximate overlap defect small relative to ell⁴ norm after cutoff, and bounded local action (if action already above threshold, conclusion trivial). The support plus sublinear buffer may involve exponentially many fine faces for shrinking physical instantons; original deterministic bare strong-face atlas permits polynomial-size rosters and counts only strong bare faces. Thus even exact local total action threshold does NOT imply bare U_B strong-energy event (smooth instanton can have all weak bare plaquettes), nor coarse hard owner conversion under actual sampler. Need actual same-history coarse action/visibility/concentration argument at packet scale or locally source-aligned weak alternative. No full U08/U09 gate, no score.