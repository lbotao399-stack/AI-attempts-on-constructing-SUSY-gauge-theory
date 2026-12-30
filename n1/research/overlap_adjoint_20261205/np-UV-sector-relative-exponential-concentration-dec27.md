# Exponentially concentrated ordinary-sector UV norm readers via two separated small clusters

26 Dec UTC; follow-up to wave38 exact anomaly-curvature reader and selected-centre fibre comparison. Research-only, no score. Conditional on the same pinned actual fixed-ratio massless AP trajectory and its ShortDistance/Products/Connected/Volume estimates. No new bare or complex coupling comparison; no uniform all-weight source bound or assertion of #981 H_all sector decomposition.

## 1. Actual input and fixed geometric choice

Old `overlap_short_distance_dec25.md` **d15ad761d9ce7ffdf0b246d21c0c47e56441c27b**, (1)–(3), Lemma1 (a,b,c), Theorem2 (7)–(12); `overlap_composite_products_dec25.md` **cbd49ed9fdf7295ae6f73b539d1163f0c75be4c6**, especially connected recursion and cover lower bound (13), volume/chessboard input; old Short's Connected (2)–(3), Local distinguished-root count, linear (1) as specified there. Exact physical #955 Older fields **9619a59c52f07cfea9d24405b46bfa1a675e0575** (10) and low onto map; #977 Sectors **6796a9758621aeedf3eb7ae0f3dc992f681d19de** §6 Eq (14) projection variance, Operators **5fdc4007b02847b5bae766d53876d553a19fee4e** bounded heat slabs. This uses ordinary H_sep, not new H_all equality or fibre transfer.

Fix a finite list of old level-q normalized local singletons of weights 3,7/2,4, with fixed smooth compact profiles in scaled coordinates (including profile derivatives) and vectors bounded in the finite-dimensional normalized coefficient norm. Each test has scale a_q=a_0 L^-q. Within each of two groups the supports are in one O(a_q) ball, with pairwise disjoint distances ≥δ a_q; the two groups have a fixed physical separation T>0. Choose T much smaller than the fixed physical chessboard cell side ℓ0=3/2, e.g. ℓ0/16, and place the joint support with fixed positive margins from its faces at every large q. A common translation makes this possible. For the finitely many small q use any existing finite-list limit bound; not needed for asymptotic. Reflecting and filling such a union in all cells retains fixed margins and a fixed number k of labels per cell. The geometry is *not* all labels in one shrinking a_q ball; the original theorem is extended narrowly below by its support-dependent proof, not directly invoked across disjoint macroscopic centres.

For each field, its original level-q normalization is exactly the physical fixed-q stencil transport of Short (2), on one previously selected common subsequence, including actual finite lower/profile coefficient corrections. For q-dependent normalized numerical vectors bounded in that basis the estimates are uniform. A physical O line reader may be divided by its common nonzero short-scale amplitude (declared scheme). Derivative descendants of low fields such as D=∂J carry one additional explicit engineering a_q^-1 and a fixed differentiated *profile*; the old normalized stencil family suffices after factoring that engineering power. No arbitrary weight>4 physical polynomial application.

## 2. Extension of Lemma1 and scalar partition error to this union

Short §1 originally centres every label near common z_q. In the proof of (a) the only support-size input for a singleton is its one O(a_q) profile, hence the same p_q L^{δ(s−q)} sup bound and O(L^{4(s−q)}) root count hold at each translated centre, independent of the separation of the two centres. This uses the same ρ'_s and same fixed C^5 norms. In (b) every set of ≥2 labels has descendant supports separated by at least 2δ_1 a_q; a larger actual separation only improves the lower cover estimate. Therefore the same e^{-E_s} high-scale reserve with E_s=c L^{.95(s−q)}/b_q, onset K0=O(log b_q+log log p_q), holds. To justify *total* norms at q even when the union is not contained in an a_q ball, use the same distinguished occurrence/root estimate of Lemma1(c)/Local §2 in the (b) recursion: one input occurrence carries its total norm, all others sup norms, and a linear occurrence costs at most CL. For singletons total cost is p_q L^{(4+δ)(s−q)} by the root count. For multiple inputs choose one fixed original root label, recurse along its parent component, and spend spare cover at mixed joins. At s≥q+K0 high-scale exponential absorbs L^{C_k(s−q)} and any fixed-degree polynomial p_s factors. On q≤s≤q+K0, fixed number ≤k−1 nonlinear joins along any tree and CL unary contractions over K0 steps give p_q^C after summing roots and scale times (K0 grows logarithmically in b_q, with (CL)^K0≤p_q^C). Thus every total array/scalar bound at q remains ≤p_q^C, independent of centre separation. This is the finite-degree distinguished-root argument, not counting all points in the macroscopic hull as roots. All scalar increments inherit actual joined support before evaluation; this is the same support datum used by the old scalar extraction with spare cover.

Below q, Lemma1(c) literally uses only the total norm at q and the distinguished-root single-block C_A L^-3 contraction. Nonlinear merges have ≥2 factors of the decaying bound. Hence
```
 |A_s(I)|_1+|W_s(I)|_1 ≤ p_q^C L^{−(29/10)(q−s)}, s<q .
```
No new support test derivatives except the fixed C^5 of the translated profiles. Same independence of q,N,d.

For Theorem2 (7)–(12), choose filled fixed ℓ0 cells containing the two-cluster union with fixed margin. Within one filled cell the above extended Lemma1 governs the whole list. Intercell sets have at least the original lower cover c_0(m−1)L^{19s/20}, because *each* original label is still a fixed distance from any face (choose margin ℓ0/8 or smaller fixed, adjust c0 and s0). Use the exact original weight Ω_s with **one** cell factor Λ_s=L^{(14/5)(q−max(s,s0))}, not one per small cluster. Since k fixed, original inequalities (10)–(11) follow with increased powers of p_q and the fixed new c0; no increase of source order in the thermodynamic fill. Scalar totals cancel for sets within a cell in residual word, including either or both small clusters. Cross-cell scalars obey the original spare-cover estimate. Thus residual bound (8), hence partition bound (7), holds for this two-cluster union and every sublist with error ≤p_q^C a_q^{14/5}. This proof uses baseline RP and chessboard at fixed cutoff limits, not modified density or a shrinking physical cell.

## 3. Mixed scalar coefficient across the fixed internal gap

Take J containing at least one label from each of the two macroscopic-separated small clusters. Every nonzero connected occurrence producing this A_s(J) or scalar increment W_s(J), before extracting numerical scalar, has descendant supports meeting both clusters. By original Products (13)/cover lower rule and fixed T, its cover n≥ c_T L^{19s/20} for sufficiently large s, uniformly in q. This is the geometric lower bound used for two different filled cells, now between two distinct fixed-physical-margin groups in *one* cell. No use of the number m of cells in this lower-bound argument. Take the cover reserve before summing parent roots and scalar extraction, as in Short Theorem2 interpolation (11) and its Scalars paragraph: use a spare cover unit for the total sum, leaving a factor exp(−c_T L^{19s/20}) on any such mixed term. The original source flags, descendants and actual joined support remain attached even when the result is numerical. One may bound the mixed scalar absolute sum by p_q^C L^{C_k(s−q)_+} times the same exponential for s≥q/2. Indeed below q the ordinary norms are no larger than p_q^C (the stronger contraction bound also available); above q use the marked bound with extra cover and the distinguished occurrence root count from §2 and the ordinary p_s≤p_q L^{δ(s−q)}. Spare exponent absorbs all fixed powers and scale sums. This estimate is from the *pre-extraction connected term*; one cannot simply infer it from the size of the scalar number after forgetting the support.

Split the scalar total w_J=Σ_s W_s(J) at s=q/2:
- s<q/2: use the total contraction bound of §2, geometric summation gives ≤p_q^C L^{-29q/20}.
- s≥q/2: reserve above and L^{C_k(s−q)_+} imply at most p_q^C exp(−c'_T L^{19 q/40}) (adjust constants for integer floors), uniformly for every cutoff depth.
Thus |w_J|≤p_q^C L^{-29q/20} for **every mixed J**. No independence of the two clusters is assumed at the lattice or in the selected mixture. Note γ=29/20 here refers to exponent of the variance bound, not a perturbative order.

Apply scalar partition approximation in §2 to union and both individual groups. All partition terms with only pure blocks factor into the product of the respective pure scalar partition sums (group signs retained; reflected norm product is even). Any nonfactorizing partition contains a mixed w_J and the remaining finite many w coefficients bounded by p_q^C. Subtract exact product of the two group expectations using each residual estimate. Hence
```
 |ω(W_q^(1) W_q^(2))−ω(W_q^(1))ω(W_q^(2))|
        ≤ C_T p_q^C (L^{-29q/20}+a_q^{14/5})
        ≤ C'_T p_q^C L^{-29q/20}.
```
All cutoffs/volume limits in original order, uniform q-dependent normalization *before* native physical amplitude restoration. Mixed-set weight here simply one q per label and one cell factor as original, so no weak moving-scale or derivative-source theorem needed. This is the fixed-gap two-small-cluster analogue of the prior mixed-rebase proof; both groups normalized at same q.

## 4. Centre projection variance

For a fixed level-q singleton profile (or any fixed finite degree positive slab product), construct heat-slab operator B_q on its actual H_sep as Sectors §1 (1a), with slab width ε_q=C a_q. Let Y_q=B_q^*B_q Ω, so scalar z_q(λ)=||B_{q,λ}Ω_λ||² equals the component norm of the root profile appropriate to its smear/shift. As in #977 §6 (14), conditional expectation of Y_q in the invariant subspace E H=L²(μ) equals z_q. Indeed test against bounded central z that commutes with both slabs. Then
```
Var_μ z_q = ||E Y_q||²−|<Ω,Y_q>|²
 ≤ ||e^{-T H}Y_q||²−|<Ω,Y_q>|² .
```
T is strictly positive **fixed physical time**, chosen small as §1, not T a_q and no limit T→∞. The RHS is the reflected two-group connected expectation (group Y_q and its reflection shifted by 2T), with each group containing a fixed finite number of level-q normalized profiles, supports of different factors placed in separate heat slabs with fixed scaled positive gaps. For one-field B, Y_q has just two factors. Use true reflected labels and ordering; even group. Fixed shifts/reflections preserve the normalized coefficient norm. Exact #955 Eq(10) transfers those finite low separated word means and reflected pair-products between old common mixed functional and new ordinary H_sep **for each fixed q and T**. No equality of old/new Choquet or centre probability law; no q-dependent error in that dictionary. Thus the two-cluster estimate applies in new centre law, although its proof uses the older fixed-ratio marked hierarchy. Result:
```
Var_μ z_q ≤ C_T p_q^C L^{-29q/20}.
```
This is a relative-scale error on the chosen bounded normalized stencil, not on arbitrary unnormalized microscopic fields. If physical field G(q) is its norm times deterministic common nonzero amplitude squared, divide by that same amplitude on every fibre; mixture normalized value converges to finite positive free Gram, and ratio error is bounded by the same exponentially small absolute error times inverse normalized norm bounded for large q. The one-point centred/bilinear cases use the same argument for singleton group and its reflected mate; component-mean correction by bounded coefficients and exponential concentration. Spin nontrivial O,J,R means vanish by actual fibre Spin4, not assumed for scalar condensate.

For any fixed γ with 0<γ<29/40, Chebyshev and (1) p_q subexponential imply
```
 Σ_q μ{|z_q−E_μ z_q|>L^{-γq}}
 ≤ C_T Σ_q p_q^C L^{−(29/20−2γ)q}<∞ .
```
Borel–Cantelli gives |z_q(λ)−mean|≤L^-γq for all sufficiently large q in almost every fibre, no independence needed. Countably many fixed profiles/normalized forms can be included, and q-dependent bounded vectors with prescribed shared coefficient histories are allowed since bounds uniform. Intersect this full-measure condition before any specified good centre selection. The same proof for complex matrix entries by polarization of bounded profile lists, and derivative tests by fixed differentiated profiles. This is exponential in q, hence beats **every power of g_q²~1/q**. Not all possible flat effects: a_q^γ itself is exponentially small in 1/g² and may dominate even smaller flat components.

## 5. Consequence for fixed-profile relative action benchmark

Apply to the two engineering-normalized O norm profiles of wave37 same actual q and finite fixed shape dilation. Divide each by the same deterministic nonzero physical O amplitude squared; normalized reflected free denominators bounded away from zero for suitable chosen profiles. Then almost every good ordinary centre fibre has
```
log(G_{O,1,λ}/G_{O,1}) − log(G_{O,0,λ}/G_{O,0}) = O_λ(L^-γq).
```
Amplitude factors cancel and scalar mean subtraction irrelevant to O spin2. Thus the conditional actual mixed-functional pointwise O profile-shape coefficient (from separate weak-order transfer proof) transfers to almost every such selected ordinary fibre with o(g_q^{2n}) errors for every n, in the same exact physical line and reference history:
```
log(C_{M,1,λ}²/C_{M,0,λ}²)
 = −(3l log L/(2π²))g_q²+o(g_q²).
```
Here C_M is wave38's independent positive anomaly/curvature reader; common nonzero anomaly and current action at the selected fibre cancel exactly in the two-profile ratio. Appropriate scalar/branch denominators chosen nonzero as previous note. Combining fixed benchmark 256/9 gives at least one measurable physical profile deviation of order g_q² in log relative action strength, including in a good chosen ordinary sector, conditional on that pointwise theorem and actual RG estimates. No numerical κ/g², no absolute physical coupling calibration, and no assertion that deviation is genuinely flat rather than ordinary higher-loop/normalization effect. The new sector-concentration bound does not prove any unestablished mixed-functional o(g²) theorem, but removes an extra sector-relative error obstacle for existing fixed-order ones. Does not prove every arbitrarily varying q profile (separations must obey fixed scaled δ and fixed degree), arbitrary high source weight, H_all decomposition/equality, active measured-source collision, #880 local plaquette score transport, or changing spin regulator order.

Signed OpenAI Dot GPT-6 /root/944_ward_math independent conditional research note.
