# True AP/Z normalized angular complement: actual marked and three-plane Gram tails

Original AP β8 N6 zero bare mass physical transfer X=K^1/2 V K^1/2, V=v_W F, actual Z=Tr_phys X^6. Native normalized heat K on 648 raw spatial links and true physical Gauss projection throughout. Q_N projects onto the union of raw angular labels n>N on at least one spatial link. This projector is gauge and center invariant, commutes K; it need not commute V/X. Phase Gram use exact original three plane input W (orthonormal columns), not scalar direction aliases.

## Thermal population directly normalized by true trace

Take B=V^1/2 K^1/2 on physical Hilbert (X=B†B). For any Q=Q_N,
   Tr(Q X^6)=||X³ Q||²_2≤||X^{5/2}||²_(12/5) ||X^{1/2}Q||²_12
               = Z^(5/6) ||B Q||²_12.
This is Schatten Hölder and polar identity, no approximate truncated propagation. Let D=K^1/2 Q, initially on full raw gauge Hilbert. Its squared kernel diagonal constant k_Q includes actual angular cut. Dropping larger physical projection for an upper is allowed because Q commutes Gauss, and right projection contracts Schatten norm. Use positive point-integral representation of D V D and rank-one gauge reproducing vectors. Since ||F/F00||_6^6<exp(104) on every field from prior native AP determinant proof, with exact scalar S1=∫v_W F00 one gets ||B Q||²_12≤e^(104/6) S1 k_Q. Physical gauge-constant Fock vacuum gives Z^(1/6)≥S1 by scalar Jensen on actual X. Hence
   Tr(Q ρ)≤e^(104/6) k_Q, ρ=X^6/Z.
There is no independent absolute Z bound in this tail ratio and vacuum is the same actual paired normalization. Result applies to total physical AP Z; do not use vacuum as an odd-only trace lower.

## Same true Z with original adjacent marked fermion connector

Use exact native lower-row response 216 G1,row=||K^1/2 l R||²_2/Z, R=V K^1/2 X² with original magnetic l=c(f). Orthogonal high output tail is
   ||Q K^1/2 l R||²_2/(216 Z).
Indeed its adjoint factors X² B† [V^1/2 l† K^1/2 Q]. The first factor has Schatten-(12/5) norm Z^(5/12) (its square-on-left is X^5), and the last factor squared Schatten12 is governed by D l V l† D. This retains actual positive Fock response after marking; pointwise Schatten6 cost ≤||l||² ||V||_6 ≤2592 ||V||_6 by CAR and true magnetic source cap. Using same physical vacuum cancellation gives marked high-output tail ≤12 e^(104/6) k_Q. No phase restoration condition from raw two-seam slices; l is the original coherent operator with full source spin/color. High+low output HS squares add exactly, never requiring low/high cross estimates.

## Exact factorial angular bounds and strict finite cutoff

For product normalized beta8 link kernel k(1)=e^8/z(8)<30, union gives
   k_Q ≤648·30^647 Σ_(n>N) (n+1)^2 q_n(8).
Native exact Bessel series gives q_n≤2·4^n/(n+1)! at n>680 (I1≥4, I_(n+1) leading term times exp(16/(n+2))<2). Next weighted term ratio ≤4(n+2)/(n+1)^2<1/2. All constants and e^(104/6)<10^8 checked rationally. Results:
 - N=680: actual unmarked discarded Gibbs fraction <10^-255, marked adjacent output tail to G1,row <10^-254;
 - N=2900: unmarked <10^-6000.

In normalized genuine 3-plane half Gram M=W†X³X³W/Z, remove only HIGH output labels Q_N. Missing PSD matrix is W† X³ Q_N X³ W/Z, whose operator norm ≤Tr(Q_N ρ). Thus cutoff N680 yields absolute directed tail certificate for all complex phases simultaneously. For strict relative preservation under no measured m0/Z, actual physical Schatten bound gives Z/S1^6≤e^104·30^3888<21^35·30^3888. Combine previous exact native m0/S1>3.2e−11 to get m0^6/Z>10^-5854, and full 3-plane lower λ_min≥(4e−12)^6 m0^6/Z. At cutoff N2900 subtract tail <10^-6000 from this actual-Z normalized matrix, proving retained Gram λ_min>10^-5923. This is a genuine strict finite physical lower, but neither near 10^-187 nor a small practical diagonalization.

Only the high-angular complement is paid here. Most finite 0≤n≤680 modes, including complement of the 649 occupied source truncation, so far unmeasured; do not infer global G1, actual Z, or numerical convergence from the tail bound. No sampling, GPU, push, or milestone change.

Replay python -B -W error check.py exact Fraction/factorial comparisons.
