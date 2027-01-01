# Actual weak discrete near-harmonic SU(2) curvature gap by local anchor interpolation

December 31. Extends U13-continuum-harmonic-SU2-curvature-sharp-action-gap-dec31.md to literal actual weak discrete raw curvature under a precise near-harmonic and localization/mean regime. Uses independently accepted B7-U13-actual-discrete-refined-Kato-local-anchor-interpolation-receiver-dec31.md mechanism for spinor, adapted to bundle 2-form; actual curvature commutator-energy/Hodge already B1 accepted. No interpolated gauge connection, no arbitrary cutoff F substituted for raw curvature.

Consider sequence true actual SU2 links on fine periodic torus side n→∞, actual principal plaquette F_ij, uniform cap η→0, E=||F||₂² bounded, D=||∇_A F||₂>0. Assume
 ||d_A F||₂+||d_A*F||₂=o(D).
Here d,d* are actual covariant forward exterior and adjoint, not continuum. Either (i) F has literal support compactly contained in a lifted finite region away from seams, with zero extension and weak enlarged support (actual raw F itself; no unproved cut-off), or (ii) full periodic F with n^-1||F||₂=o(D), so scalar Sobolev mean term negligible. Then actual continuum-normalized chord action ½Σ r(U_p)² ≥9π²/8−o(1). This is a deterministic actual discrete gap on these hypotheses; not assertion typical quantum histories satisfy them.

## 1. Actual second differences small from exact Hodge and curvature commutator energy

Actual d*d+dd*=∆_A+𝓒, 𝓒=Σ e_j∧ι_i[T_j,T_i^-1], proved previous U13/B1. On actual F, whole commutator norm ||𝓒F||≤C√η D: expand [T_j,T_i^-1]=(Ad exp(T_i^-1F_ij)−1)T_i^-1T_j, compare inner shifted F by covariant first differences and generator shifted F similarly; actual commutator-energy Σ||[F_ij,F_kl]||²≤CηD², and analytic exp remainder controlled by Cη times commutator. Thus ||∆_AF||≤C(||dF||+||d*F||)+C√ηD=o(D), since d,d* op norms fixed.

Let K=Σ_ij||d_i d_j F||². True shifts d_i normal. Exact
 Σ_ij <d_i d_jF,d_j d_iF> = ||∆_AF||²+Σ_ij<d_jF,[d_i*,d_j]d_iF>.
The additional actual shift comm op≤Cη gives error CηD². Swap difference [d_i,d_j]F norm ≤C√ηD by same true curvature comm lemma. Hence K≤||∆F||²+CηD²+C√η√K D; absorb, obtain K≤C||∆F||²+CηD²=o(D²). Analog signed reverse differences since T unitary and true commutations. This proves second-order smallness, not an assumed continuum approximation.

## 2. Local anchor interpolation for actual transported 2-form

Use standard continuous multilinear scalar hats w_i on unit cubes, smooth bounded local scalar partition φ_k over fixed-radius anchors, sum1. In each anchor frame define local vector interpolant Ψ_k(y)=Σ_i w_i(y) Ad(U_{k←i}) F(i) (all six oriented components at their site, fixed true coordinate path per anchor/vertex). Global scalar u(y)=Σ_k φ_k |Ψ_k| continuous, periodic or compact supported as appropriate. No global vector interpolation/gauge choice.

Actual anchor path mismatches on F have integrated norm²≤CηD² by same finite loop comm-energy estimate (transported F differed by finite true ∇F; fixed loops). Partition derivative error Σ∇φ_k(|Ψ_k|−|Ψ_k0|) consequently O(√η D) in L². For ordinary local derivative ∂_μ Ψ_k, edge increments compare to transported actual d_μF with same loop error. Jensen over transverse hats and integrate: each genuine μ-edge belongs to 2³ cubes, each transverse hat integral 1/2³, so leading integrated coefficient EXACTLY ONE, local anchor φ sum1 (for upper bound can drop exact φ placement using weighted edge comparisons). Young yields ∫Σφ_k||∇Ψ_k||²≤(1+ε)D²+C_εηD².

Interpolate actual forward d_iF at vertices: difference of local ordinary ∂_iΨ_k from such interpolation controlled by second differences (endpoint forward differences translated by one edge) and actual local holonomy errors; loops on d_iF have op Oη, hence ≤CηD. Summing exterior wedge gives ordinary d Ψ_k essentially interpolation of actual d_A F with L² error ≤C(K^1/2+√ηD), o(D). For ordinary contraction use actual −d_i*F; forward minus negative adjoint d_i+d_i*=−d_i*d_i has second-difference norm, also o(D). Thus ∫Σφ_k(|d Ψ_k|²+|d* Ψ_k|²)=o(D²).

Pointwise flat bundle refined Kato from continuum note applies to these local vector interpolants: |∇|Ψ_k||≤√(2/3)|∇Ψ_k|+(1/3)(|d Ψ_k|²+|d* Ψ_k|²)^1/2. Combine local Jensen, partition error and gradient coefficient with ε→0 after limit:
 ||∇u||²≤(2/3+o(1))D².

## 3. Sharp scalar Sobolev and magnitude lower

Piecewise constant ar f(y)=|F(i)| at cube anchor. Actual finite path differences give ||u−ar f||₄≤C Σ_i||d_iF||_ell4+Cη||F||_ell4. Nonsharp lattice Sobolev on actual covariant vectors by scalar Kato+positive multilinear interpolation:
 ||χ||_ell4²≤CΣ_j||d_j χ||² in compact support, or +Cn^-2||χ||² periodic. Apply to χ=d_iF, K=o(D²), n→∞, hence norm difference o(D)+Cη||F||₄.

Improved actual Hodge integrated cubic gives 2Σ H(F)=D²−||dF||²−||d*F||²+O√ηD²=(1+o)D². Exact pointwise cubic bound |2H|≤(8/√6)|F|³, Hölder and bounded E imply D²≤C||F||₂||F||₄², so D=O(||F||₄). Consequently ||u||₄≥(1−o)||F||_ell4.

Use sharp scalar continuum 4D Sobolev S=3/(4π√6). For compact support directly. Periodic torus side n, finite smooth partition χ_j subordinate to lifted charts with Σχ_j²=1, ||dχ||∞≤C/n. Then ||u||₄²=||Σχ_j² u²||₂≤Σ||χ_j u||₄²≤SΣ||∇(χ_j u)||²=S||∇u||²+CS n^-2||u||². Scalar interpolation L²≤C||F||₂²; mean hypothesis removes additive term o(D²). Thus
 ||F||_ell4²≤(S·2/3+o)D².

## 4. Actual discrete energy threshold

Combining Hodge and cubic:
 (1+o)D²≤(8/√6)||F||₂ ||F||₄²≤(2/(3π)+o)||F||₂ D².
Divide D²>0 to obtain ||F||₂≥3π/2−o. True weak cap ensures Σ r(U_p)²=(1+o)Σ||F||², Wilson half action ≥9π²/8−o. No continuum gauge interpolation or spectral regularity assumed.

This is stronger than a smooth continuum near-stationary analogy, but only actual near-harmonic raw curvature and support/mean conditions. For a local packet cutoff of a general raw history, must prove weighted versions of actual commutator/Hodge and boundary derivative terms for genuinely cut F (not equal raw curvature); not automatically this theorem. Also no proof deterministic predictor metric failure yields this near-harmonic regime, or actual strong owner/gauge action MGF at this threshold. Parent/B1/B7 notified for peer. No U score.