# Actual b=3 nonlinear block reentry: quadratic missed contact and unit detector pressure

Same original AP overlap and canonical first-step Gaussian contact, true Haar/Wilson/collar at beta=4 log N. Refines the native mirror signed-source cofactor test; this proves a conditional quantitative reduction to two actual local detector pressures, not their ambient smallness.

## One literal block, all other histories retained

Fix one actual native b=3 block B. Hold all other actual Q rows and contacts fixed (they may already be arbitrary deterministic forward/mirror hybrids). Let Q_+,Q_- be the two original block restrictions with real gauge-covariant opposite root frames aligned by the same native intra-cell path. Put δQ=Q_+−Q_-, Q_0=(Q_++Q_-)/2, P_±=Q_±*Q_± on that block. These are exact spin/color rows, not a linearized gauge proxy. The other contact V_ext is unchanged. Write V_±=V_ext+τP_±. On this block the true elementary plaquette-switch estimate gives δQ*δQ≤e_B I_B with e_B=min(C,C Σ_B D_p).

For 0<ρ≤1 define the actual positive common contact
 V^ρ_* = V_ext + τ[(1+ρ) Q_0*Q_0 +(1+ρ^-1) δQ*δQ/4].
Young's exact square inequality for Q_0 ± δQ/2 shows V^ρ_*≥V_±. Applying it again to Q_0=Q_±∓δQ/2 shows simultaneously
 V^ρ_* ≤ W_± + κ_B I_B,     W_± = V_ext + τ(1+ρ)^2 P_±,     κ_B=C τ e_B/ρ.
The entire uncontrolled entering contact now has **quadratic geometric size** δQ*δQ, while linear-in-angle differences sit in protected parallel rescaling. This does not assume small G, captured Schur modes, or invariance of the native forward tree. To compare the two endpoint sources it is enough to share a positive envelope. If a parity-covariant auxiliary output is explicitly needed, average this envelope with its true parity transform; both dominate the two endpoints, and one must retain the transformed defect terms when estimating its size rather than treating the chosen alignment as inversion-invariant.

## Exact positive-coefficient comparison at the existing shape

Use T(V)=Pf(C[D+V]) with the actual positive orientation and compatible real positive contacts. For a positive auxiliary literal-source orbit projection P_s with scale σ, write F_s(V)=T(V+σP_s)−T(V). For a real unit block detector D_B=I_B (spin, color and all original sites in B), define at the original endpoint V
 U_0(V)=T(V+D_B)−T(V),
 U_s(V)=F_s(V+D_B)−F_s(V).
These are the **actual native unit detector reentry pressures**, including full Pf, literal source support and original other block histories. They do not depend on an invented local Gaussian or on moduli of an unweighted resolvent.

Let A=T(V^ρ_*)−T(V), B_s=F_s(V^ρ_*)−F_s(V), nonnegative. The previous exact rank-two quaternionic Pf coefficient theorem gives all assertions below even through Pf zeros. Freeze U and expand the Pf jointly in the positive parallel coefficient t multiplying P_±, in u multiplying D_B, and s multiplying P_s. Every coefficient is nonnegative; degree in t is at most local r_B/2. For the protected W rescaling t:τ→τ(1+ρ)^2, each nonconstant t monomial grows by at most d_ρ=(1+ρ)^{r_B}−1=O_{r_B}(ρ). Therefore
 T(W)−T(V)≤d_ρ T(V),     F_s(W)−F_s(V)≤d_ρ F_s(V),
 and U_0(W)≤(1+ρ)^{r_B} U_0(V),     U_s(W)≤(1+ρ)^{r_B} U_s(V).
Here mixed differences are positive independently of commutativity, since they delete all monomials not using the stated coordinates. In particular the **parallel mixed source error** is relative to the actual source augmentation F_s(V), not the entire top partition.

On κ_B≤1, positivity of all nonconstant unit-detector monomials gives
 T(W+κ_BD_B)−T(W)≤κ_B U_0(W),     F_s(W+κ_BD_B)−F_s(W)≤κ_B U_s(W).
Together,
 A≤d_ρ T(V)+ C κ_B U_0(V),     B_s≤d_ρ F_s(V)+ C κ_B U_s(V).
This is the controlled nonlinear reentry estimate. It handles comparison of literal signed two-row sources by the previous through-zero inequality C q/σ [B_s+sqrt(A B_s)] at each same-field endpoint. No spectral sign, unit insertion size, or ambient pressure for U_s is presumed. The unit size numerical value 1 fixes the diagnostic; any other t0>0 uses κ_B/t0 and the analogous unit contact.

## True random-block geometry supplies β^-1/3, but not the detector pressure

Choose B uniformly independently among actual first-step cells. At the original normalization the actual Wilson-energy pressure implies E e_B≤C/β under positive top or original absolute raw source law (using the already established true absolute pressure). For the positive source-augmented top with fixed-rank bounded projection P_s(U), possibly shape-dependent, the same raw partition pressure proof applies: monotonicity gives Z_{T_s}≥Z_T, and the unnormalized Pf is bounded by e^{CV} uniformly for σ bounded, so the same pure-Wilson upper and thermal tail hold for this positive augmented measure. This does not assert an analogous bound after adding arbitrary q(U) weights without checking its true pressure lower.

Choose the genuine geometric event e_B≤β^-2/3 and set ρ=β^-1/3. Then κ_B≤Cτ β^-1/3 and d_ρ≤C β^-1/3, so both positive budgets above are bounded by β^-1/3 times their **actual endpoint unit reentry pressures** on the good random-block event. Its bad probability under the original absolute source law is O(β^-1/3); charge its actual |n| mass separately, not T-mass times a guessed sup ratio. Analogously, the original positive top/sourced-top bad masses are small in their own normalizations. If comparing two actual endpoint source laws, the same pressure must be verified for each before charging its own bad mass. For a specified rooted block one needs a rooted |raw| law estimate; coarse translation of the unsourced top does not imply that estimate.

To exploit this estimate for a physical signed bound, supply the true integrated q-weighted U_0,U_s and F_s(V) at the original normalization, with correct paired source/adjoint motion on the complement. They are local cofactor pressure objects involving a **fixed-rank** unit detector, not a volume-scale mass alteration. If those pressures have uniformly bounded ratios at the intended marked scale, this candidate supplies a real β^-1/3 local reentry gain; if they are dominated by ultrasoft source-active configurations, that is exactly what the true pressure must test. Iterating over V blocks or many RG scales requires summable original-source influence and actual pressure control at every changed history; the pointwise polynomial theorem does not allow adding O(V) identical errors or replacing all intermediate Pf normalizers by the initial one. No ambient score or publication.

The unit diagnostic can use the smaller true detector D_B=Π_ran(δQ_B*) instead of full I_B. Its rank is at most one terminal block's spin/color row count; it commutes Γ,J_C, is gauge covariant and Borel even if rank jumps. The exact inequality δQ_B*δQ_B≤e_B D_B and all pointwise positive coefficient comparisons still hold, since D_B(U) is held fixed during that field's reentry. No derivative of this diagnostic projection in U is used. It is a genuinely source/mirror-direction-specific detector pressure rather than an artificial mass on every fine site in the block. Its adaptive choice does not justify an averaged pressure lower independent of the same native gauge history.

## Simultaneous genuinely sparse reentry and its exponent

For M disjoint b=3 blocks in one same-history comparison, apply the Young envelope simultaneously as a block direct sum. Its parallel degree bound is now M r_B/2 and its prefactor (1+ρ)^(M r_B)−1=O(Mρ) when Mρ≪1. Take the actual joint unit detector D_union=direct sum of each range projection Π_ranδQ_B*, and missed scalar κ=Cτ max_B e_B/ρ. The preceding cofactor estimates hold with actual union U0,Us (no claim these factorize). If M independently selected or uniformly sampled genuine block labels with M≤β^α, α<1/2, the original absolute-source and top pressure control bad mass by union bound O(M β^{p−1}) for threshold max e_B≤β^-p. Balancing Mρ, κ and this bad loss with ρ=β^-q, q=(1+α)/3, p=(2−α)/3 yields common geometric factor β^−[(1−2α)/3]. Ranking order and actual detector count are preserved; no individual gauge field resampling or independence assumption about their energies. This gives a useful same-history sparse nonperturbative separation, conditional on the **joint** actual source-specific unit pressure. It does not cover all V cells, or even O(β) distinct necessary scales, by pure geometry.
