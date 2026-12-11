# R156: ideal Gibbs collar exchange and an exact bank-information criterion

D06 Issue #300 / evidence PR #303, original Wilson–Majorana, Renko6626, native Dot Astra analysis; no Codex. Scientific input 9c5a6750729a12cd3c405267db446650e404ef38, frozen criterion 496b64b7c802cf87e13431a8b22630ea45a352a2. Use the same positive ungated fundamental R134 bridge at zero added source in homogeneous strict all-AP subpole. Inputs: replica_seam151.md c19ba555723f149a20d7c32ae2a0d05fbd909601 §1, replica_routing152.md 8fd60d0008fe61625f560c90957e5d18fd47f431 §§1,4, patch_exchange153.md 8e71962031e089760c9cbe64275a8aa2807d431c §1, alternating_splice154.md fd468f203321c90db5658cfe7b15f7c059d2ac46. The physical angular, pressure and signed-source estimates remain separate.

**Split the actual middle, not the primary kernels.** Condition on the genuine retained outer states, and on the untouched third middle copy if present, denoted together by τ. For both selected copies use the same deterministic split of all middle-owned links into inner A, integrated C, outer B. A contains the complete left primary read (both gauge and polynomial-trace halos), B the complete right one, and C neither. Assume a wide separating collar so the endpoint sets of all A links and all B links are disjoint. If w is the actual positive single-copy middle weight, let
     
    K(a,b) = ∫ w(a,c,b) dc
     
with normalized product Haar on all C links. This includes all Wilson plaquettes and all middle compressed-trace interactions; no C factorization. K is separately gauge-invariant in a and b: independently specified endpoint gauges on A and B extend to one site gauge on the middle, the C Haar integration absorbs it, and w is a gauge-invariant cut weight. This argument only uses a disjoint endpoint chart, not statistical independence of those fields.

For z=(a_1,a_2,b_1,b_2), the normalized retained density is exactly
     
    p(z) = Z_τ⁻¹ P_left(a_1,a_2;τ) P_right(b_1,b_2;τ)
                   K(a_1,b_1) K(a_2,b_2),                         (1)
     
where P_left and P_right are the genuine primary seam sums or permanents, including the held spectator when present. The normalizer is for this conditional joint density, not for each ordered bank separately. Let σ swap only a_1 and a_2. Each primary positive factor in (1) is unchanged. The signed factor L(z)=ell_left(A;τ) ell_right(B;τ), |L|≤1, has L∘σ=−L: the left difference or determinant swaps its two selected labels, the right is fixed. C is absent from L exactly; pairs in the three-copy use the prescribed label average when reinserted into the full orbit.

**Exact collar redraw.** From (z,c) propose σz and independently draw c′ from the true joint actual conditional D(dc′|σz). Accept with min(1,p(σz)/p(z)). On each oriented pair of banks and two collars the accepted flux relative to the bank reference is
     
    min(p(z),p(σz)) D(dc|z) D(dc′|σz);
     
it is symmetric and the rejected part stays put. This is an ideal reversible conditional procedure, not a claim of efficient sampling. It attains the coarse overlap in marginal_splice_review156.md, which bounds anything preserving these same endpoint marginals. Its log ratio is the genuine four-log K odds; no extra shape penalty, arbitrary endpoint independence, or favorable conditional overlap has been assumed. If one implements a sharp registration whose frames depend only on unchanged kept data and seeds, its fiber action on C is Haar-preserving and its moved A only additionally gauge-translated, so (1) gives the same marginal odds. This equivalence is **not** asserted for a raw registration which reads discarded variables or changes a kept bank other than by exchange and a permissible gauge translation. Integrating away the primary read to obtain a larger formal overlap would invalidate the sign flip.

One can implement the same sign symmetrization directly with two-point bank orbit averages:
     
    U(z) = L(z) (p(z)−p(σz))/(p(z)+p(σz)).
     
Strict positivity gives a nonzero denominator. U is σ-invariant and has E_p U=E_p L by change of variables, with the same retained outer states. It is not the pointwise signed factor of an unsymmetrized proposal. Its absolute residual is exact, not an inequality. Write m=E_p|L|, and for m>0 set ν(dz)=|L(z)|p(z)dz/m. Then
     
    E_p |U| = ½ ∫ |L| |p−p∘σ| dz
            = m TV(ν,σ_*ν).                                      (2)
     
Indeed replace the outer factor p by (p+p∘σ)/2 against the invariant |U|, then cancel and use |L|∘σ=|L|. The gain over m is precisely ∫|L|min(p,p∘σ) dz. If m=0, the residual is zero. Thus a negligible overlap bound proves that this *particular* estimator's improvement is small; to prove small residual by this construction one instead needs actual near-symmetry of the weighted bank law (or small m already).

**A genuine sufficient information input.** Regard the pairs A=(a_1,a_2) and B=(b_1,b_2) as two banks, always conditional on the same τ. Simultaneously relabeling both pairs preserves p and |L| by (1) and the primary parity. Hence ν_A is swap-invariant, and σ preserves ν_A⊗ν_B. Because TV is a metric invariant under σ, with natural logs in KL, triangle and Pinsker give
     
    E_p |U| ≤ m min{1, √[2 I_ν(A;B)]},                            (3)
     
where I_ν=D_KL(ν || ν_A⊗ν_B). The normalization by m is not presumed harmless; for example an estimate merely below O(1) for unweighted overlap says nothing by division through a small m. A second bound keeps the natural m weight without needing a separate weighted estimate:
     
    m I_ν(A;B) ≤ I_p(A;B),     E_p |U| ≤ √[2 m I_p(A;B)].         (4)
     
To see (4), use q=p_A⊗p_B and run the same stochastic testing kernel on p and q, independently accepting each bank with probabilities |ell_left(A;τ)| and |ell_right(B;τ)|. The joint KL on (A,B,outcomes) equals I_p(A;B), since the outcome law conditional on A,B is identical. The outcome decomposition of KL includes the nonnegative contribution m D_KL(ν||q_conditioned_on_both_accept), plus the other nonnegative terms. Under q the accepted conditional remains a product because both the test probability and q factor over the banks. KL to any product dominates I_ν, by separating out both marginal relative entropies. This proves the stated bound; if I_p is infinite it is vacuous. Integrating over τ must keep its genuine distribution. Bounds (3)–(4) are sufficient criteria, not a uniform estimate of bank information, and no physical error is paid without actual scale estimates. In particular no claim of D06 completion, score or obstruction-register change.

The independent finite algebra in IntegratedCollar156.lean checks the paired residual (2) and exact flux symmetry on a finite reference, not continuous measure disintegration, Pinsker, or Wilson estimates. Strict Lean 4.36.0 warnings-as-errors exit 0 with three finite declarations and only propext, Classical.choice, Quot.sound. The companion checker validates finite flux and normalized bank identities, including entropy chain bookkeeping as exact formal logs of rational arguments. These checks do not infer small actual bank information.
