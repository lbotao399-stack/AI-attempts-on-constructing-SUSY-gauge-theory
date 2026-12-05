# Near-staple compact geometry gives a genuine small logarithmic AP vacuum sign window

This extends the exact original AP Pfaffian vacuum sign comparison from algebraic near-pole masses to −κ/(1+β_N)≤m≤0 for a sufficiently small fixed universal κ>0, at β_N=4 log N. Both positive and negative Pfaffian configurations are integrated against the identical original Wilson weight. Result:
  
  Z_AP/Z_abs ≥ 1−exp[−c (1+β_N)^2]
  
for sufficiently large N, with c>0. The numerical κ is not fitted or estimated as the actual critical mass coefficient. No claim holds here for an arbitrary m∼−1/log N, a fixed negative mass, a marked Ward numerator, or the target score. The method produces a specific new bound on bounded scalar literal F12 contact as a separate consequence.

## 1. A normalized one-link small tube estimate at the correct thermal width

Fix the complete exterior of one spatial link. In the exact absolute-Pf law the link has density proportional to |p(q)| e^{k a·q} on unit quaternions S³, with ||a||=1 and 0≤k≤Cβ_N because the Wilson staples are linear in that link. p is the full raw Pf polynomial of bounded degree D independent of volume (it affects only finitely many fixed-size endpoint rows); use absolute p, even in the negative-mass regime. If the conditional denominator is zero this is a null exterior. Let ρ=(1+k)^−1/2. There is uniform domination by
  
  C_D ρ^-3 (1+d(a,q)/ρ)^(2D) e^{-c_0 d(a,q)^2/ρ²}
  
with respect to Haar, where d is spherical geodesic distance. Proof: rotate a to the north pole and use the stereographic chart z with |z|=tan(d/2). Then p=P(z)/(1+|z|²)^D and P has degree ≤2D. On the product of one three-dimensional ball |z|≤ρ, finite-dimensional polynomial L1 norm equivalence applied to P(ρ y) bounds its scaled coefficients by C_D times ρ^-3 times ∫_{B(a,O(ρ))}|p|. Conversely that scaled coefficient bound gives |p(q)|≤C_D times the same normalized local integral times (1+d/ρ)^(2D): for d≤π/2 use |z|≈d; for d≥π/2 use (1+|z|)^(2D)/(1+|z|²)^D≤C_D and d≳1 to absorb ρ^-2D. Chart densities and (1+|z|²)^D were bounded on the scaling ball. The exact exponential there is within a fixed factor of its maximum e^k, so the normalized envelope follows from e^{-k(1−cos d)}≤C e^{-c_0 d²/ρ²}. The formula remains uniform for k≤1 since then ρ is comparable to one.

For any two-dimensional real coordinate plane E in R⁴ and 0<r≤ρ/2, integrate the envelope over ||proj_E q||≤r. The Haar measure of that tube in a geodesic ball B(a,R) is ≤C r² R (allow R≥1 by the global r² bound). To verify it write q=(w,sqrt(1−|w|²)u) for w∈E with |w|≤r≤1/2 and u∈S¹⊂E^perp. Haar in these variables is a constant multiple of dw du; at fixed w u is restricted by the cap to an arc of length O(R), by the chord metric and sqrt(1−|w|²)≥sqrt(3)/2. Summing shells R=(j+1)ρ yields
  
  P_abs(||proj_E q||≤r | all other links) ≤ C_D (r/ρ)^2 ≤ C_D′ (1+β_N) r².
  
For r>ρ/2 adjust the universal constant and use the trivial probability bound. This is uniform in both the Wilson staple and the exterior Pf polynomial, with no missing e^{Cβ_N} or degree-dependent power of β_N. The finite fixed degree affects only the constant. Any left/right quaternion multiplication or inversion of the link is an orthogonal map, so the same lemma applies to its appearance in a fully oriented plaquette.

## 2. A curvature irreducibility threshold of order 1/β_N, not 1/β_N²

At any spacetime site retain the two local spatial plaquettes P_12,P_13 and write their imaginary parts p,q. Let S_x=(I−Ad P_12)†(I−Ad P_12)+(I−Ad P_13)†(I−Ad P_13). Its least eigenvalue obeys
  
  λ_min S_x ≥ 4 |p×q|²/(|p|²+|q|²).
  
This is the two-plane eigenvalue determinant divided by trace; take zero lower bound if the denominator is zero. Thus if |p|≥|q| and λ_min S_x<t, the component of q perpendicular to the p-axis has squared norm <t/2. Swap p,q for the other case. Fix all exterior links but the distinct pivots U_2(x+e_1), U_3(x+e_1). When applying the bound to q given p, condition further on the first pivot; the second one enters only its own plaquette in the chosen pair. The plane E is the two imaginary dimensions perpendicular to the fixed axis. Apply the single-link tube bound and integrate the remaining pivot; do the symmetric conditioning for the other case. If an exactly zero axis occurs, choose any direction in the vacuous double-zero case. Consequently
  
  P_abs( λ_min S_x<t | outside the two pivots ) ≤ C_D (1+β_N) t.
  
This does not require conditional independence of the pivots (their Wilson staples can share another plaquette), nor of distinct sites in the full Pf measure. At t=ε/(1+β_N), choose ε small once so the bad-event probability ≤C_D ε is an arbitrarily small fixed number. The summed covariant path gradient inequality is exact with this S_x threshold just as before: t mass_good≤C ⟨w,M_4w⟩.

## 3. IMS boxes at logarithmic mass and actual sign ratio

The earlier raw AP orientation and Wilson accretivity argument applies unchanged: negative Pf implies a real Wilson zero at s∈[m,0] and a covariant 4D AP Laplacian Rayleigh quotient ≤2|m|. Cut it via gauge-covariant IMS into a box of side O(R), R≈A sqrt((1+β_N)/ε) for a fixed large A. The localized Rayleigh quotient is ≤2κ/(1+β_N)+C/R². Choose A sufficiently large and κ≤c ε/A² (or smaller), so the exact good mass bound t^-1 C energy is ≤1/2. Moreover R² times this energy is uniformly bounded independently of ε and N. Four-dimensional diamagnetic Sobolev and Hölder now force at least c_* R⁴ bad sites in that box for fixed c_*>0, as in the algebraic proof. Using disjoint plaquette support extraction and iterative exterior conditioning, not independence, joint bad probability is ≤(C_D ε)^(c′_* R⁴) for a fixed disjoint subcollection. There are ≤2^{C R⁴} subcollections and at most N⁴ boxes. Make ε small enough after fixing A and κ/ε, so the combined probability is ≤N⁴ exp(−c R⁴). At β_N=4 log N this is ≤exp[−c′ (1+β_N)²]. Since Z_AP/Z_abs=1−2 P_abs(Pf<0) exactly, this proves the stated genuine tight vacuum sign comparison. Constants are uniform for the accepted bare mass subwindow and all large cutoffs. It does not show that the unknown actual tuned sequence lies in the window, and orientation/zero sectors are as in the algebraic proof.

## 4. A sharper literal scalar AP contact denominator, but no marked transfer inference

For the literal F12 frame, choose just one outer clover link, which appears in one leaf. At fixed exterior its varying full imaginary quaternion vector is translated by the other three leaf vectors and scaled by a fixed nonzero factor; ask whether it falls within r of any prescribed point b∈R³. Project onto two imaginary directions perpendicular to b (arbitrary if b=0), reducing this to the same great-circle tube event. Thus uniformly in the exterior P_abs(||F12(x)||≤r)≤C (1+β_N) r². Choose r²=c/(1+β_N) so this probability is ≤1/2. The original raw signed expectation of the bounded gauge scalar ||F12(x)||² differs from its absolute-law expectation by O(P_abs(Pf<0)); the actual normalization conversion has just been proved. B_sp^-1≥1/(7+m) and translation invariance yield true canonical literal contact C_00(0)≥c/(1+β_N). This sharpens the previous large-power bound in this subwindow, but does not compare the **complete marked Pfaffian cofactors, inverse insertions, or time-propagated Ward numerator**. Nor does it establish an O(1/L) Wilson–Nambu overlap screen at m≈−κ/β: the matched accretive energy bound still includes m_-, and the new sign control alone cannot erase that physical bare-mass term.

Exact check_X3_native_log_sign_axis_tube_geometry.mjs passed 153,721 integer checks of the strengthened two-axis Rayleigh bound and the exact tube chart Haar Gram determinant. Uniform normalization and arbitrary-center geometry are proved analytically above. The single-link scaling is sharp in its power: for constant p, center a on the tube circle, k≫1, and r≲ρ, the product subregion of transverse radius r and circular arc length cρ lies within a distance O(ρ) of a. It has weight at least c e^k r²ρ; the full integral is at most C e^kρ³, so this family realizes Ω((r/ρ)²). Thus improving the universal one-link estimate to a smaller thermal width cannot be a route to arbitrarily large κ; the present theorem relies on a sufficiently small prefactor, not on an estimate of the actual tuning coefficient.