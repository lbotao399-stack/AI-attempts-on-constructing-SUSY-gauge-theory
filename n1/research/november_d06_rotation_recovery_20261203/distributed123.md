# Distributed Haar rotation of a whole original hot loop

D06, original Wilson–Majorana, Issue #300 / PR #303, human Renko6626, native Dot Astra AI. Input 46b9bc4d2e951d018f9dce1f5a054ecf4b349d18; unchanged original signed normalization, even AP seam, κ→1/8, β=4 log N under the inner subpole calendar and frozen milestone 496b64b7c802cf87e13431a8b22630ea45a352a2. Uses R122 middle122 (9da9e3fa5fe5e1f32219efbff0ebf6679036c6e5), cofacial122 (17e34aa8ef498256676aca8958c1bd5f21cf2f64) and reviews. This further method uses neither a good-exterior cut nor a tilted physical measure. It is complementary to the strong-exterior normalized analytic bounds of residual123.

**Actual restricted physical result.** For a doubly repeated elementary spatial square on the original two adjacent clocks, carrying true spins j₁,j₂≤.16β of the two loop factors, joint original conditional integration gives a finite Grassmann effective mark whose coefficients cost at most poly(β) exp[−(j₁²+j₂²)/(1.26β)] times the original row price, also when the two base squares coincide. For one square alone the denominator is 1.13β. The improvement over individually resampling one/two largest links or applying the R122 cofacial estimate is possible because the source factor is a pure harmonic of the whole **ordered loop product**, with the same degree even though the winding grows. This does not work for arbitrary joint link isotypes. The resulting original literal compatible hard sector includes top-top windings r=.02350 at physical W≈1/N, a family not covered by the earlier *two-link /3.01 certificate* at this r. Not a strict lower bound on the physical covariance, nor a global D06 advance to completion.

### A prefix action before Berezin integration

Take a fixed simple cycle of m distinct unoriented links, with oriented variables g₁,…,g_m. Holding the rest of the actual four-dimensional configuration fixed, the base measure of the integrated links is product Haar, but their **conditional Wilson law is not product**. Use cumulative products V_i=g₁⋯g_i (V₀=1); triangular Haar invariance makes product Haar the same in the V coordinates. For a real Cartan generator X with fundamental eigenvalues ±i define Θ_z by V_i↦ exp((i/m)zX)V_i, where i here is the INTEGER index 1,…,m, not the imaginary unit. It preserves product Haar for real z, has inverse Θ_(-z), and rotates the full loop V_m on the left by exp(zX). In the original variables the i-th oriented link moves only by
```
 g_i ↦ V_(i−1)⁻¹ exp(zX/m) V_(i−1) g_i .
```
In particular even along the continued curve from a real physical tuple all the conjugating axes are real-unitary conjugates of X by the *original* prefixes, independent of z. For reversed stored links use the algebraic inverse. Several edge-disjoint cycles admit independent real parameters and axes.

Let C be the bare path component f_j(V_m) for a repeated loop (or joint such functions on separate disjoint loops, tensor contractions allowed), each f_j with exact central spin j in its own **single product variable**. The physical row weight and bounded number of local stencils P, with any temporal color/spin bridges at the correct clocks, stay separate. All remaining selected-link dependence other than the declared harmonics must be controlled under the prefix actions; here it is only that bounded-degree P and the original local exp H on the selected links. No claim for an additional unknown high-frequency spectator that traverses this loop. Write W for the full real joint Wilson plaquette factor touching all selected links. Apply the real measure-preserving substitutions followed by isotropic axis average. Moving Θ from the harmonics to the reverse action on W P exp H and analytically continuing each parameter gives the bilinear equality
```
   (∏ m_j(i t)) ∫ C W P exp(H) dHaar
      = ∫ C E_axes [(W P exp(H))∘Θ_(-i t)] dHaar .
```
Here i in i t is the imaginary unit; m_j(i t)≥e^(2jt)/(2j+1). This is an equality between compact holomorphic integrals uniquely continued from real angles; it does not change variables at an imaginary group element. On the RHS conjugating axes depend on only the real integration tuple and the artificial choices of X. Bound the true shifted plaquette half-traces by their real value plus cosh(T_p)−1 in real part: on the real translation curve each product derivative of order n has norm ≤T_p^n, and at imaginary arguments odd orders do not affect the real part. Here
```
 T_p = Σ_cycles k_(p,l) t_l /m_l,
```
where k_(p,l) counts links of cycle l in p. W itself is the exact pointwise base factor. The finite stencil and exp H exterior coefficient norms remain bounded at these shifts, since the number of distinct eliminated links and their Grassmann support are fixed independently of the winding and β. Therefore division only by the unchanged positive scalar ∫W and by the finite Grassmann unit B=⟨exp H⟩_W gives the effective coefficients bounded by raw sup times
```
     poly(β) exp[β Σ_p(cosh T_p−1)−2 Σ_l j_l t_l] .
```
B⁻¹ is taken at **real** field, costs a fixed constant, and is not a conditional Pfaffian inverse. This formula covers any bounded roster of fixed edge-disjoint simple cycles under the stated whole-cycle harmonic condition; volume uniformity for cycles of growing length or rank is not asserted. The conditioned marginal generally is not a product over remaining links.

For one original elementary square there is one face with k=4, exactly 20 with k=1: four edge stars of six, sharing no other elementary face. Thus Σ T_p²=(9/4)t². For two squares on successive clocks their internal faces are distinct; the only possible shared faces are temporal plaquettes with one corresponding spatial link from each square, at most four. Hence
```
  Σ T_p² ≤ (9/4)(t₁²+t₂²)+(1/2)t₁t₂ ≤ (5/2)(t₁²+t₂²).
```
For one loop choose t=j/(1.13β), for two t_l=j_l/(1.26β); the maxima of T_p are below .15, and cosh x−1≤.501 x² there by direct Taylor summation. The stated weights follow. For equal aligned loops one could optimize cosh exactly instead; the displayed rounded constants are sufficient. Prefix assignments with unequal increments are possible but not used.

### From a suppressed conditional amplitude to the literal original source

Apply the replacement from middle122 and its wider-stencil review to all *distinct links of these two true squares at the original two clocks simultaneously*. The joint innovation O−R has expectation zero against any insertion avoiding the selected links; only the bounded overlapping-footprint rows survive, giving poly(β)W³ on the hard transverse diagnostic. R reads only one extra time layer on either side and has fixed Grassmann rank even as d increases. Reflected padded squares and the hard-time geometric sum on the true physical transfer, close-clock undivided fixed-rank contacts, good Wick/absolute Pfaffian real positive representative, and summable crossed contractions apply exactly as in the cited source; both orderings and the complete compatible color/spin projection are used. No assumption that the physical signed gauge marginal itself has nonnegative spectrum. If the effective coefficient sum has price ε, its hard row costs polyβ ε²+sp. In the fixed doubled-square family put j₁=j₂=d=floor(.02350β), with the central projectors on actual Ad(P^d) before fixed endpoint stencils. The overall bare two-leg hopping weight is s_κ^(8d), s_κ→s∞=(4−√11)/5. Bounded shape choices per anchor, endpoint shifts and weights, and polynomial spin-projector prices do not change strict rates. In fact with r=47/2000,
```
   8r log(1/s∞)+2r²/3.01 < 3/8 < 8r log(1/s∞)+2r²/1.26.
```
Consequently this original compatible high-top family has the actual O(polyβ W³) hard bound W≥c/N (the R118 retained-shape S convention for identical projected spatial bases is also satisfied: .27·8r+3.9·2r<.60). No claim that every spin/fermion contraction on this family is nonzero or that other methods could not pay it. No change of route, ledger, D06 acceptance or statement about the unpriced generic signed source or soft/adjoint wall terms.

**Checks.** Distributed123.lean has seven strict Lean 4.36 scalar incidence/arithmetical checks. verify_distributed123.py verifies exactly 960 noncommuting rational prefix actions with literal link displacement, inverses and final product; 1029 placements of a second square on a finite wrapped torus; exact power and log margins. Analytic Haar duality, physical normalization and transfer are not formalized by these tests.
