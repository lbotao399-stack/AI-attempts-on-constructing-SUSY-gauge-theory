# R138: quaternion transverse leakage is the actual site electric force; complete the radial square with the original Haar coefficient

D06, original all-AP signed Wilson–Majorana Issue #300 / evidence PR #303, input 10907de7c0c0148059638c48c6026751a5c8bef0. Same frozen acceptance, physical p_i, placements, intertwiners and both admitted strict-subpole calendars as ward138.md (1)–(6); no alternative transfer or normalization. Human operator Renko6626; native OpenAI Dot Astra lane r138_ward, independently reviewed separately.

The Haar probability-width bound does **not** turn the remaining site electric Gram into a small scalar. Its discarded direction is physically identifiable: it is exactly the relative electric force. This gives an identity for an additional full constituent and a real cross-source square completion (no low-band approximation). Source pins: R114 electric_clover_candidate114.md b225da5a1794616ac3e306167d042ed2cbebcaf9 (1), exact left/right angular generators with T_a²=−I/4; R115 electric_candidate115.md 7fdc2384262321fa4505acdc919eee24a08baf0c (1)–(2); R135 physical_tangent135.md 5ce06f93e14920da28523e5bf823a72d3ac6d4fa (1),(17)–(20); R137 haar_adjoint137.md ea0670ef6363301d62c3a91a702c910cb1134296 (1); original_electric_spin_exponential_moments.md e51c0833e60f793290b59e3047ee3a8de7168916 for the actual thermal j²,j⁴ moments. Earlier native E14 and all-slab/source-transfer pins in ward138.md. No new score/G.

## 1. A complete four-component identity, not just a positive bound

For a stored edge e choose the *same* D=D_e^a as the outgoing left or incoming right derivative in R114, and let τ^a(u)=2D_e^a u for its unit quaternion vector. The real rows of R_e(u)=(u,τ¹,τ²,τ³) are an orthonormal basis of R⁴ at every link (infinitesimal left/right multiplication by the three orthogonal unit imaginary quaternions after the factor 2). R_e acts by bounded pointwise 4×4 multiplication; it does not commute with the transfer. For site input η_i form the true one-step bounded-insertion raw frame
```
 A_(e,i) = (T M_(uα(e)) η_i / λ_i)_(α=0..3).
 R_e A_(e,i) = (z_(e,i), −(2/β)a_(e,1)^*η_i,
                           −(2/β)a_(e,2)^*η_i, −(2/β)a_(e,3)^*η_i), (L1)
 <η_j,z_(e,i)> = √(λ_j/λ_i) (b_e)_(ji)^X .
```
Here a_(e,a)=J^-1 D_e^a J, operating on the actual site placement; the starred force includes the derivative of the genuine Cholesky coefficient. The radial component is (1) of ward138.md on one edge. For the transverse components the original Wilson electric kernel gives EXACTLY
```
 τ^a(u)·v K(u,v) = (2/β) D^a_u K(u,v).
 Σ_α M_(τα^a) T M_(uα)=(2/β)J* D_e^a K J = −(2/β) a_(e,a)^* T .
```
In the middle, D differentiates the full K output but only its e-factor varies; it does NOT differentiate the two outer J. By a_D^*=−J*D J^{-*} the last equality includes the true relative force and does not claim uniform boundedness of J^-1. Physical η_i are smooth and T compact injective. Every differentiated one-step block here acts on that smooth core; (L1) does not require a uniform arbitrary-input bound for T M T^-1.

For the single-quaternion frame the projection onto the physical isometry range on this covariant vector is precisely the radial part. Indeed w↦(u_α w)_α is an isometry on physical w. Its adjoint contracts u and then projects to physical; here that contracted z_(e,i) is already invariant: Σ M_α T M_α=J*K b_e J commutes every gauge transformation. There is consequently no extra Gauss-sector leakage to drop in (L1). The three tangent entries are the full one-endpoint adjoint force.

Let ν_ei be the true normalized one-link relative spectral law of ward138.md. Equation (L1) gives the exact four-component Pythagorean identity
```
 ∫(q−1)² dν_ei = ||z_(e,i)−η_i||²
                         + (4/β²)Σ_a ||a_(e,a)^*η_i||².           (L2)
```
The radial remainder has an actually smaller thermal order. Indeed its squared p_i mean is Σ_(i,j) p_i (λ_j/λ_i) |(b_e−I)_(ji)^X|². By Hermiticity and (λ_i−λ_j)(λ_i^{N−1}−λ_j^{N−1})≥0 this is ≤ν_X[(b_e−I)²] (Tonelli on symmetric finite cuts). The literal raw b(0)=I₂/I₁ differs from 1 by O(β^-1), and 0≤b(j)−b(0)≤C R_j/β², R_j=j(j+1), from the actual positive Wronskian; ν_X(R_j²)=O(β²) by the original one-link thermal spin tail. Thus **the radial mean is O(β^-2)**. Combining ward138.md's actual thermal spread O(β^-1) about one with (L2) shows Σ_(i,a) p_i||a_(e,a)^*η_i||²≤Cβ. Equivalently, the mean raw second moment about one equals the displayed transverse force contribution plus a nonnegative O(β^-2) error. This does not give a lower bound on that transverse term, or an at-power strict transition estimate.

## 2. Cross-source square with the exact Haar coefficient on each real profile

At site x and direction μ choose exactly the two stored edges e,f of R135's plus-clover P=D_e^L+D_f^R componentwise. Do not replace the plus by the Gauss difference: the tangent bases in (L1) use those two derivatives, both in the same color frame at x. For any physical i put
```
 S_i = R_e A_(e,i) + R_f A_(f,i),        z_i=z_(e,i)+z_(f,i),
 b=b_e+b_f,        δ=3/(2β),            c_h=cosh(log(λ_i/λ_j)/2).
```
The vector S_i is a real-four-component field with entries (z_i,−(2/β)a_P^*η_i) where the last entry abbreviates the full 3-vector. Its norms and all overlaps include the physical gauge/Fock Hilbert inner product *after* complete color contractions. At an arbitrary distinct or equal physical external pair, including the thermal ties, (L1) gives
```
 <η_j,z_i>+<z_j,η_i> = 2 c_h b_ji.
```
Consequently, in the R135 two-placement representation of the normalized B tangent, the following **exact equality of those positive-magnitude site electric and Haar terms** holds per x,μ, keeping the c_h of the Haar term. In R135 (18) the complementary raw midpoint P Gram retains its own c_h before the (19) paid approximation; no equality of B with the full original intrinsic A is asserted:
```
 (1/(4β))Σ_a <a_(P^a)^*η_j,a_(P^a)^*η_i> + (3/16)c_h b_ji
   = (β/16){ <S_j,S_i> − <z_j−δη_j,z_i−δη_i> + δ² 1_(i=j) }.     (L3)
```
Indeed the norm difference of S and z yields 4/β² times the force Gram. The cross terms from shifting the radial vector by δ give exactly 2δ c_h b_ji; the scalar term restores the i=j value. Per direction the true Haar coefficient is 3/16 on EACH edge because both endpoints carry half the bar f_e and the original coefficient is 3/8. Summing against the arbitrary original real f_x and then putting back the OVERALL negative sign reproduces precisely those site+Haar terms of R135 (1),(18); the raw midpoint electric c_h P*P/(4β), magnetic clover and full flip retain their separate actual coefficients. The exact residual in converting B to the original intrinsic A or logarithmic entry remains as in R133–135. (L3) cancels a shared radial component algebraically; it does NOT assert that the signed difference of the remaining squares or the entire source is small. In particular S_i uses R_e,R_f BETWEEN the two genuine one-step propagations in a cross term, and these matrices must not be commuted through T. The radial norm itself uses a **neutral** propagated b insertion, because z_(e,i)=Y b_e ψ_i/√λ_i, also following by the coefficients in (L1). Neither this auxiliary radial propagation nor the double quaternion propagation represents a new physical contact; the original b′ and EOM/graded contacts stay unchanged.

This identifies the site-electric channel with actual frame leakage and treats all its mixed two-edge color terms, rather than appealing to a generic degree-of-freedom count or applying the quaternion bound to adjoint-gradient spectra. Next useful hypothesis would concern the genuine common external overlap of tangent-polarized one-step quaternion frames together with those neutral radial terms and the rest of the literal source, not generic decay of short rectangular Wilson loops.

The companion finite Lean checks scalar products/weights, and exact symbolic rational-quaternion checks exercise the real normalized left/right derivatives, orientation, signed radial shift and mixed force, including strict pairs and ties. They are not a proof of original infinite-dimensional uniformities.

Native author replay: strict Lean 4.36 at trust zero/warnings as errors exited 0 (three declarations, standard propext/Classical.choice/Quot.sound or fewer, no sorryAx). Python -I -B exited 0: five immutable inputs; 1458 left/right quaternion frame calculations, 4374 exact Cayley derivatives, 81 exact two-edge square completions, 81 sign-error countercontrols, 27 thermal radial pair AM–GM sums.
