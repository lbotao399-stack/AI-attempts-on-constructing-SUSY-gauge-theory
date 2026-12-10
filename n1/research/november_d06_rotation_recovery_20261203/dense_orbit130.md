# R130: genuine adjoint face concentration requires coherence across distinct spatial-translation orbits of electric magnitudes

D06 Issue #300, evidence PR #303, original Wilson–Majorana; R129 base `b835013528a4142b43483464586e2182f50dd30b`, frozen acceptance `496b64b7c802cf87e13431a8b22630ea45a352a2`. Human operator Renko6626; native Dot Astra research, not Codex. Same original normalized neutral electric midpoint, strict inner subpole equal-even all-AP calendar, β=4 log N, V=N³, fixed mass followed only by uniform averaging. No alteration of regulator, score, obstruction register, or source. The conclusion is a noncentral physical coherence supplier and a precise limitation of that supplier for uncharged screw moments, not a bound on those moments.

## Claim

Let E_s be the complete commuting Peter–Weyl magnitude-roster projectors (n_e=2j_e), including the actual Fock and Gauss fibers. Partition rosters into orbits O of the *geometric* three-dimensional periodic spatial translation group and let E_O=Σ_(s∈O)E_s. Let ρ=X^N/Tr X^N be the actual physical positive electric-midpoint state. On the source calendar,
```
   inf_{σ : [σ,E_O]=0 for all O} D(ρ||σ) ≥ (1−o(1)) V log β,                (1)
```
where D is quantum relative entropy in nats and σ ranges over physical positive normalized density matrices in the same Hilbert space (not required to be thermal). The statement is a liminf bound divided by V log β, uniformly in the admitted mass, and includes arbitrary coherence within each translation orbit, arbitrary angular-index coherences inside each E_s, and arbitrary Fock entanglement. In trace distance the infimum tends to 1. The witness uses adjoint, hence center-blind, plaquette curvature. The older R129 parity min-entropy bound e.g. (2V−2)log 2 did not control these orbital coherences.

For the orbital dephasing channel Δ_O, all uncharged translation characters of ρ, and all their finite-difference moments D_m, are **exactly unchanged** by Δ_O. Nevertheless Δ_O ρ fails our adjoint concentration witness. Hence the coherence forced by (1) is across *different* orbit blocks, rather than a proof of coherence among translated rosters in a single orbit. A further exact small-support phase-blindness result below specifies what extra nonlocal information is needed. No estimate D_2=O(polyβ N^-4), thermal high-total-momentum depletion, or D06 closure is claimed.

## 1. Real physical input and an adjoint test

Use actual `screw_density128.md` cfd2e8ce1e784267a3c4863f756fe414720a9cb5 and `dense_annulus129.md` 7c0ccf958c34e7de3eb66174c03c8835722dbfbc §§3–4, with R128 annulus `screw128.md` fa338596c6254e23c0c4b3b6bfc5e9ac7d80f94c. Choose any fixed sufficiently small δ>0, e.g. δ<1/12. For each orientation at most δV magnitudes exceed C_δ√β except with probability exp(−c_δ V); all three directions and every nonzero translated roster have at most V/3 unchanged edges in each orientation except with probability exp(−cV). Use their intersection P, a translation-invariant projection and sum of E_s. This uses only the genuine R128/129 upper electric count and translation separation. In particular P need not commute with X or magnetic multiplication. By `dense_bridge129.md` 34d939677164e4aa575f9c008763cc22d6a5e2ad Eq.(1), for every predetermined set A of distinct spatial faces at this exact electric midpoint, E_ρ exp(tβ Σ_A I_p) ≤ H_N C^|A|, H_N≤1+C₁ exp(−c₁β²), I_p=1−Tr_f U_p/2. This preserves the full original signed normalization, Gauss, Fock and AP sewing; no independent Gibbs edge hypothesis.

Define J_p=1−Tr_ad U_p/3=(4/3) sin²θ_p for SU(2) class angle θ_p. Then J_p≤(8/3) I_p; J detects neither center sign individually. For fixed A₀>0 put r=A₀ logβ/β, Q the multiplication projection on at most δV faces (among all 3V spatial faces) with J_p>r. A prescribed ℓ=ceil(δV) distinct bad faces force Σ I_p>(3/8) r ℓ. By the original bridge MGF and union over at most 2^(3V) subsets, for fixed δ>0 and sufficiently large β,
```
       Tr ρ(1−Q) ≤ exp(−c_δ V logβ).
```
Use floor/ceil immaterial for noninteger δV (choose Q with fewer than ceil(δV) bad faces). Unlike Q restricted to one cut roster, this Q is invariant under every geometric translation and Fock seam. For Haar H at any fixed basepoint, μ{J(H)≤r}≤C r^(3/2) for small r: sin²θ≤3r/4 confines θ to two intervals of length O(√r) near 0 and π; Haar density (2/π)sin²θ gives O(r^(3/2)). This is noncentral angular concentration, not exact center signs.

Let T=PQP, a positive contraction and legitimate two-outcome POVM effect. By two projection losses and Hilbert–Schmidt triangle,
```
    Tr ρ T = ||QP√ρ||²_HS
           = 1−||(1−P)√ρ||²_HS−||(1−Q)P√ρ||²_HS
           ≥ 1−ε_P−(√ε_Q+√ε_P)^2.
```
Here ε_P,ε_Q are the actual missed Born probabilities. Thus p=Tr ρT=1−O(exp(−cδ V)); no claim of a joint projective measurement. T commutes with all U_d because P and Q each do.

## 2. Sector bound with angular-index and Fock correlations retained

Work in the ordinary, not tree-fixed, full product-Haar spatial link and Fock space, containing the neutral Gauss-invariant Hilbert space as a closed subspace. Each E_s consists of functions in the finite Peter–Weyl n_e block on every link, tensor the finite Fock factors, intersected with the neutral subspace. For any single link e with fixed n, a Hilbert-space-valued function in that exact PW block satisfies
```
   ||ψ(H)||² ≤ (n+1)^2 ∫||ψ(H′)||² dH′ .
```
Indeed write ψ=Σ_(a,b) √(n+1) D^n_(a,b)(H) v_(a,b), using Schur orthogonality. Pointwise Cauchy–Schwarz and unitarity give Σ_(a,b)(n+1)|D^n_ab(H)|²=(n+1)^2. The v's may be arbitrary vectors; neither density diagonalization within n nor a product Fock wavefunction is needed. The inequality remains true after other links are fixed almost everywhere or integrated with vector-valued coefficients.

Use precisely the actual triangular Haar face roster of screw128 §1: types (1,2),(1,3), based x₁=0,...,N−2, total M=2(N−1)N². Each selected face has its own fresh positive direction-2 or direction-3 link in layer x₁+1, with the other transverse link in layer x₁, and both direction-1 links fixed. Never duplicate the fresh link; dependency of fresh variables is only from lower to higher layer. For s in P, at most 2δV selected fresh links have n>C_δ√β. The event Q implies that at least L=floor(M−3δV) among the selected faces have both good curvature and low fresh magnitude. The slight floor costs no leading term. The roster of low fresh magnitudes is fixed by s, not by the measured field. Union over subsets of L good faces among this fixed roster; at most 2^M choices.

For a fixed chosen subset, fix all direction-1 links and all nonselected fresh links. Integrate selected fresh variables in descending layer order, no event left on a higher layer, and at a single layer every selected event uses its unique fresh link and known lower-layer links. For fixed remaining variables the plaquette holonomy is a Haar-preserving left and right multiplication of the fresh link or its inverse. Its J≤r set therefore has measure O(r^(3/2)), exactly, irrespective of other links. Apply the one-link PW evaluation bound and integrate out this variable; remaining dependence is still a vector-valued PW function of every fixed remaining magnitude (equivalently its squared L² marginal). Iterate; no independent **thermal** plaquette or conditional law is used, only ordinary Haar integration and representation algebra in a fixed sector. For cofinal β, every selected edge contributes at most
```
          b=(1+C_δ√β)^2 C r^(3/2)
           ≤ C_δ,A0 β^(−1/2)(logβ)^(3/2) <1.
```
Consequently, uniformly for any vector ψ_s in a P-accepted E_s,
```
        ||Q ψ_s||² ≤ 2^M b^L ||ψ_s||² .                            (2)
```
This proof is unaffected by Gauss projection since it was an upper bound on the larger space and did not evaluate functions on a measure-zero gauge section. It differs from the R128 tree gauge *thermal metric* bounds.

## 3. Orbit blocks, entropy, even momentum conditioning

Every orbit O has at most V distinct magnitude rosters; its entire orbit is either accepted or rejected by P. For a vector ψ=Σ_{s∈O}ψ_s in an accepted orbit, the triangle inequality and scalar Cauchy–Schwarz give ||Qψ||²≤|O| Σ_s||Qψ_s||². Thus (2) yields the operator bound E_O T E_O≤q E_O for every O, where q=V 2^M b^L (zero on rejected orbits), cofinally q<1. It follows by trace positivity on each block and countable summation that every orbital-diagonal state σ has Tr σT≤q. This uses no commutativity of Q with E_s. Since −log q≥(L/2)logβ−Oδ(V loglogβ), L=2V−2N²−3δV+O(1), the liminf of −log q/(V logβ) is at least 1−3δ/2. Quantum relative entropy monotonicity for the two-outcome POVM gives
```
 D(ρ||σ) ≥ p log(p/q_actual)+(1−p)log((1−p)/(1−q_actual))
          ≥ p(−log q)−h(p).
```
The inequality includes q_actual=0 by the infinite-entropy convention. The actual p tends to 1 exponentially; taking liminf at each fixed δ, then δ↓0, proves (1). The same effect gives ||ρ−σ||_1/2≥p−q. The conclusion is about *dephasing* entropy, not the thermal entropy Tr(−ρlogρ). It is not an inequality in which a mass-dependent log mixture has replaced the fixed-mass state.

For the actual uncharged even translation representation one may do this also inside a momentum-selected state ρ_k=Π_k ρΠ_k/w_k, w_k=Tr ρΠ_k>0. Π_k commutes with ρ by original transfer, and T commutes with Π_k by its construction; hence Tr(ρ_k(1−T))≤Tr(ρ(1−T))/w_k. Use only sectors with w_k≫exp(−cδV), or any other regime in which this ratio tends to zero. The sector bound (2) applied to any vector in the Hilbert space, so the same q works for the orbital-diagonal comparators. This does not give a momentum distribution at arbitrary rare w_k; the undivided exponent in (1) needs no conditioning.

## 4. Exact phase blindness of this coherence supplier

U_d maps E_s onto E_(d·s) (including the actual spatial AP signs on Fock), hence commutes with E_O. Thus Δ_O(ρ)=Σ_O E_OρE_O retains exactly Tr ρ U_d by cyclicity and strong convergence of the mutually orthogonal projectors. More generally every bounded function of the translation operators has its expectation unchanged. In particular all moments D_m in R127 transverse127 7fcbf84750065b04351366451efb5d6a6115f372 are exactly preserved, with the correct AP even restriction if used. Δ_O is not a physical replacement for X^N: it must lose the Q witness. In fact its P probability is unchanged because P is a sum of orbit blocks, so for σ=Δ_Oρ, ||Q√σ||_HS ≤ ||QP√σ||_HS+||Q(1−P)√σ||_HS ≤ √q+√ε_P. Therefore Tr σQ ≤ (√q+√ε_P)^2 tends to zero despite Tr ρQ tending to 1. This proves that (1) does not imply either large or small D_m.

A sharper finite representation limitation uses the P roster separation. On the P-accepted orbits, all V rosters are distinct under every nontrivial periodic shift, and any two distinct rosters in one orbit differ in more than V/2 labels in each direction (using the R129 bound with fixed δ=1/3 and b=c_δ√β; zero differences are b-close). Let A be any bounded gauge multiplication observable depending on at most floor(V/2) distinct spatial links, with arbitrary Fock operator dependence that introduces no new gauge links; compress to the Gauss space if needed. All E_s magnitude tests outside those links commute with multiplication and with Gauss projection. Therefore
```
                  E_s A E_(d·s)=0  for d≠0, s accepted.                (3)
```
This is exact, and applies to any bounded function of all selected face holonomies whose link support fits the bound, not just adjoint polynomials. It does not apply to nonlocal resolvents or complete original V insertions with unrestricted gauge support.

Define ρ̂=Δ_O(P Π_+ρΠ_+ P)/Tr(P Π_+ρ), where Π_+ is the even projector, normalized only when its mass is positive. The actual R129 dense_annulus_review129.md 00e6d380fc0f55c280e60324b38f2583bfd820ed retains the R104 parity suppression Tr(Π_+ρ)=1−sp, so the normalization is indeed cofinally bounded away from zero. This artificial state retains the actual P-selected even translation law, which approximates the unselected even law at O(exp(−cV)) probability error because P commutes with even translations and its actual omitted probability is exponentially small. Choose a fixed representative s₀(O) of each accepted orbit. For each momentum k of the periodic translation group, define W_k on the accepted orbit by multiplying the s=d·s₀ block by exp(i k·d). The representation of d is unique, geometric free action, irrespective of internal AP Fock signs. The even unitary rephasing gives W_k^* U_d W_k=exp(−i k·d) U_d on P. Thus W_kρ̂W_k^* changes the full translation law by a fixed momentum shift, while preserving its magnitude probabilities, even parity, all orbit blocks, and the expectations of every A in (3): only the diagonal E_s A E_s contributions survive within the orbit, and scalar phases cancel. The rephasing is an exact projective translation intertwiner on accepted even orbits; here ρ̂ commutes with translations (because original ρ and P, Π_+ do and Δ_O intertwines them), and the shifted state still commutes by the character identity. It also does not need to commute with X.

These are valid physical-Hilbert-space positive states, not claimed to be Gibbs states or counterexamples to the Wilson transfer. In particular they have lost the actual global adjoint near-flat test by §3 already. The exact example isolates that local gauge-coordinate data *within* pure orbit blocks cannot fix orbit-phase coherence, even when electric magnitudes are typically very different. Actual D06 needs the full transfer-dependent coupling among the orbit blocks or a bound on the real uncharged translation deficits; suppressing nonflat center twists and forcing noncentral interorbit coherence are insufficient in themselves. No new G entry or physical power.

## Validation scope

The adjacent Lean file certifies finite orbit Cauchy accounting, the two-projection loss algebra, and scalar phase blindness, not Haar geometry or entropy monotonicity. Exact Python checks replay pinned artifacts, SU(2) symmetric power diagonal identities using rational noncommuting quaternion inputs, triangular plaquette incidences, and finite translation-roster/orbit rephasing and support guards. The analytic conclusions come from the arguments above and the genuine R128/129 thermal estimates, not numerical continuum extrapolation.

Author replay: strict Lean 4.36 / Mathlib, -t0 -DwarningAsError=true, six declarations printed (standard axioms or fewer, no sorryAx). Exact Python -I -B passed six immutable source pins, 125 exact adjoint curvature identities, 3,500 SU(2) normalized symmetric-power column identities, 1,352 triangular fresh-face reverse-elimination guards, 792 actual geometric roster shifts, 192 scalar phase identities and 340 orbit-character/diagonal-observable checks. The parent replays against actual repository paths before publication.
