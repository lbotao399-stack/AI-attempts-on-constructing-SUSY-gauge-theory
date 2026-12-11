# R137: actual strict external propagated source bound at a polylogarithmic number of lattice steps

D06 original Wilson–Majorana only, Issue #300 and evidence PR #303; human Renko6626, native Dot Astra r137_neutral_haar, independent analytical AI review required. Input 282e837a8cb7449436079424fc75413680a8ed20; frozen acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2. Same gauge-periodic all-AP physical transfer, original signed source, R74 admissible cofinal tilings, strict subpole and beta=4 log N as R136. Source inputs: R136 charged_gram136.md e6219c249cee8ee7da9c8d82ed39b19a4d770c14 §§1–4, R135 physical_tangent135.md 5ce06f93e14920da28523e5bf823a72d3ac6d4fa (18)–(20), R113 electric_fsum_lead113.md 1f06e6485b3afefc29c802e7df0cbbce7bb3ca5b §1, R74 haar_ball_wilson_graphs.md be4e1b97b58210697fd03a5f1034b26dd486e17d (1), R127 ward127.md b2632951aa62365ef79267b0f9095ae3464ac8be (1),(2),(6); companion instantaneous_window137.md §§1–2 for the actual open straight temporal color line and odd marked-cofactor good/bad estimate, haar_adjoint137.md (1)–(3),(5) for the actual midpoint Haar adjoint representation, charged_mesoscopic137.md for the definition of the propagated diagnostic. No credit/route/physical contact changes.

**New conclusion.** For any fixed A>0, at the integer internal time t=ceil(K_A beta⁶) every nonconstant constituent of the original two-placement source satisfies
```
 sum_(i,j physical: 0<h≤H_ext) p_i |G_t(O;j,i)|² ≤ C_A N^(−A).         (1)
```
Here H_ext=min(H0,sqrt(W³/B0)) is the *entire original active upper endpoint*, B0=W³+W N^(−gamma), gamma=.001695952274766236, W~P/N on either original fixed-P or joint P~sqrt(N) calendar. For the actual bounded full fermionic-flip component alone, t=ceil(K_A beta²) already suffices (it also obeys (1) at the longer common time). The corresponding normalized spatially integrated strict sigma² K_W DC bound holds for the complete sum, after adjusting K_A to pay any fixed poly(beta) coefficients. The physical internal time a t→0 even on the joint calendar, but t diverges in lattice units. This is a stronger *internally propagated* comparison, not a bound on its t=0 value, not a separated observable of the full interacting hierarchy, and not a replacement of any actual equal-clock product.

## 1. One-input bound with a genuine center mark

Write L=X or T, O one true adjoint component, ζ_i a neutral external eigenvector, lambda_i its eigenvalue and p_i=lambda_i^N/Z. L_c is restriction of the same L to the genuine one-site adjoint isotypic. For integer t≥2 with 2t<N−2, put
```
 G_t=(lambda_i lambda_j)^(−t/2) <Oζ_j,L_c^t Oζ_i>.
```
Since the only oriented external price here is (lambda_i/lambda_j)^t≤exp(t H_ext), Bessel over all neutral output j gives, before any spatial integration,
```
 sum_strict p_i |G_t|²
 ≤ exp(t H_ext) / Z sum_i lambda_i^(N−2t) ||O^* L_c^t O ζ_i||².      (2)
```
In (2) O^* is the full adjoint on smooth vectors, not compressed to neutral before taking its upper bound. At a fixed finite lattice all positive powers of the actual smoothing transfer at integer t send these vectors to smooth vectors. The interchanged sums here are nonnegative. For bounded O, the right side is at most exp(t H_ext)||O||² S_O(2t), where S_O is the genuine positive one-input moment (1) of instantaneous_window137.md. For magnetic clover and full Cholesky flip this suffices.

For midpoint P=D^a_left+D^a_right or one Haar leg O=D^a sqrt(d_e), the full O is not bounded in operator norm. Instead, on arbitrary smooth full vectors v, before any restriction to a sector,
```
 ||O^*v||² ≤ C <v,B v>,   B=I+sum_(e touched by O) R_e.                (3)
```
For P use the two-term squared triangle and ||D_e^a v||²≤<v,R_e v> at either endpoint. For Haar, the exact positive bounded central d_j≤C/beta² commutes with D and R. One can even keep that factor; it is not needed. There are at most two stored spatial edges in B, and B is gauge invariant. Combine (2),(3): without commuting B through X, it suffices to control the positive moment
```
 S_[O,B](2t)=Z^(−1) sum_i lambda_i^(N−2t)
           <X_c^t Oψ_i,B X_c^t Oψ_i> .                                (4)
```
This is a source-specific positive one-input moment with the *middle uncolored spectator at the actual midpoint*. In particular it is not the product of a separate mean spin and a charged path expectation.

Here are the additional microscopic details beyond the unmarked S_O(2t). The endpoint and center cuts, at times 0,t,2t on the direct arc (cyclically reposition the sole physical Gauss integration on the complementary arc), are distinct. Expand X=k C k, k=K^(1/2), C the true Wilson–Majorana site multiplier. With B expanded linearly, the middle insertion replaces an ordinary central electric convolution on that link by k R_e k=R_e K. Its kernel divided by the unmarked kernel on that inter-slice link is exactly
```
    (−sum_a (D^a)^2 k0)(g) / k0(g)
    = −sum_a [ beta (D^a)^2 c(g) + beta²(D^a c(g))² ],
      k0(g)=exp(beta c(g)), c(g)=Tr_f g/2.                           (5)
```
The left Casimir acts in the output variable, so the sign is the negative Laplacian, not the derivative of the Haar measure or of C. The complete sum makes it central; c and its first two normalized derivatives are uniformly bounded on compact SU(2), hence the literal ratio is bounded by C(1+beta)². The ratio need not be nonnegative pointwise (positivity is that of (4)). Schur differentiation under the actual one-link character sum is legitimate at fixed cutoff by its absolutely summable factorial coefficients even after a quadratic spin multiplier. After undoing the temporal-gauge frames, (5) is a gauge-invariant function of exactly the four links of a single temporal plaquette; the other link kernels, Fock factors and AP seam are unchanged. Using B=I plus a sum of at most two such marks is a linear expansion, never a product of several artificial cut kernels.

At the two endpoints retain the *actual* KP or K D^a sqrt(d_e) kernels of instantaneous_window137.md §1. Their ratios are bounded per component by C beta for P or C poly(beta) exp(2 beta) for the Haar case by the convergent character-derivative estimate there. For fixed direction sum first over the three color indices. Restoring the two endpoint frames transports one adjoint color index along the direct straight temporal path of length 2t at the anchor. No intermediate Gauss projection is inserted: Oψ_i is in the true adjoint isotypic, preserved by X and the invariant B. The additional ratio (5) in the middle does not rotate this transporter or introduce any open color. For the two-link P, the sum of endpoint placements is at a common anchor, so its cross terms cost at most the fixed number of bounded marked products. The middle B can be chosen the same scalar upper majorant for the whole three-color roster. The actual signed expectation of each matrix entry of this direct transporter times its three local spectators is governed by R74 (1). Equivalently use polarization on the finitely many adjoint entries as in the straight-arc construction. Select the same O(t/beta³) separated time pivots away from both endpoints and omit the at most two additional temporal links read by the middle spectator; the remaining count is ≥c t/beta³ when t≥C beta³ and 2t≤N/2. R74 does not require the spectator to be independent under the measure, only not to read the selected stored links. The comparison is on the same original signed measure. Uniformly per component of the finite color roster, because each term in the original color-summed (4) is nonnegative by operator positivity,
```
 0≤ S_[O,B](2t) ≤ C poly(beta) exp(4 beta)
                  [exp(−c t/beta⁵)+exp(−c' beta²)].                   (6)
```
Use the term without the middle spectator for the I contribution. Distinct-arc formulas apply only for separated cuts, as chosen here. The exponential envelope in beta is needed only for the non-polynomial Haar-gradient endpoint ratio; it is harmless at these times. This proof does not replace an unbounded OO^* by a guessed operator norm, use site-spin tail assumptions, or allow differentiating other factors in the measured path integral.

## 2. Time regimes, relative site, original external price

The bounded magnetic clover satisfies (6) with ordinary unmarked S_O(2t) and no exp(4 beta) cost. For the bounded actual parity-changing U_b^* at the T site, use ||O||² S_O(2t) and instantaneous_window137.md §2's exact matched adjacent coherent endpoints and native good/bad undivided bound
```
 S_flip(2t) ≤ C beta [exp(−c(2t−O(1))/beta)+exp(−c' beta²)] .
```
This is not an application of the bounded-gauge-spectator rule to D^-1. For the unbounded relative-site a_P^* use haar_adjoint137.md (5): its G_t equals the midpoint P's G_(t+1), with the same h. All chosen clocks (and their one-step shifts) satisfy 2t≤N/2 cofinally; the shorter flip clock does not need selected pivots.

On the actual external calendars H_ext≤W N^(gamma/2)≤C N^(−1/2+gamma/2), so at both polylogarithmic times (t+1)H_ext=o(1). On setting t=ceil(K_A beta⁶) the first term of (6) costs exp(−c K_A beta+4 beta) poly(beta); the second is exp(−c' beta²+4 beta) poly(beta). With N=exp(beta/4), K_A fixed sufficiently large gives (1) to any prescribed polynomial accuracy; the flip separately only needs ceil(K_A beta²) as claimed. For each physical profile use the **same t** for all constituents in the combined bound; the faster flip time is only a separate single-roster statement. The latent site/midpoint exterior basis matching is as in R135. None of these local estimates depends on the profile. Full normalized spatial Parseval at each physical pair followed by fixed-roster Cauchy–Schwarz pays its actual paired sine/cosine soft grid, including the bounded H_tau* factors and both actual half-edge weights. On the bounded strict band the original measure satisfies sigma² K_W dmu≤C p_i; hence (1) also pays the integrated squared propagated diagnostic, with no spatial-volume multiplier or charged partition division. Contact clocks remain literal; even (1) for every fixed exponent does not bound the difference between the instantaneous and propagated sources.

## Finite verification

PropagatedShort137.lean compiled via native Lean 4.36, `lake env lean -t0 -DwarningAsError=true`, with five declarations, only standard axioms and no sorryAx. These prove the original normalized quaternion Casimir ratio and its absolute envelope, the exact finite orientation factor, scalar open-arc exponent budget and two-link square inequality, not the signed open-line theorem end-to-end. A line-break parse failure in a positivity witness was fixed before final successful strict replay. `python3 -I -B verify_propagated_short137.py` passed six original/companion blob pins, 630 exact SU(2) Wilson-character coefficient checks of the genuine middle mark, 12 exact cyclic midpoint placement and false independent-factorization controls, and 36 finite open-arc price guards. The separately attributed R137 short-arc referee audited the analytic argument and ran a distinct finite checker.
