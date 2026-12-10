# R114: finite native thermal cone bridge and exact donor hole/volume price

D06 Issue #300 / PR #303, original Wilson–Majorana, input dc373320541447891e4dd757f5b19598b9406d34. Native Dot root, separate review requested. Actual all-AP strict inner subpole and common physical calendar of R111–113. This is a positive finite-cutoff weight comparison, **not** a new continuum rotation theorem, and not a claim of an unrestricted zero-temperature measure.

## 1. What the donor actually prices

Pinned November QCD at 53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7, `proof/YM/Next/ROTATIONS/Mass.lean` blob 70516ac64fe9622667be0bdf00123915aad27750, declarations `intersects` and `mass`. Read the latter's `hCash` and `A'` steps: the signed three-channel lock gives a **hole budget** δ+2a in its exponent convention; its positive weight comparison `grant` then multiplies by fuel(a,n)^2 to obtain the final **cone budget** δ+4a. Do not demand the final W^4 price on every hard-node hole term prematurely. The finite native analogue below uses the actual discrete time transfer rather than identifying the donor continuum spectral measure with the native thermal one.

## 2. Exact native lower on the interpolated diagonal hole

Use R111 `spectral_stress_candidate.md` blob 9860c490d9bef8ee1f227e0c0df65e2b463c5a9b, §"Exact fixed-reference-node test", same actual unmodified clock-even centered stress A=S_ii. The actual reflected slab width d is fixed, with positive finite pair measure w_p on ratios q∈[0,1]; both thermal arcs. Let native u_*~W→0, W≥c/N, x=z(u_*), y=z(2u_*), z=2−2cos u, y−x~W², x,y~W². The hard nodes Z_l stay in compact [c,C]⊂(0,4), pairwise uniformly separated, count m>d+4 fixed. Define

    P_s(v)=Π_l (Z_l−v)/(s+Z_l),
    Φ_s(v)=P_s(v)/(s+v),     s=(1−q)^2/q,
    f(p)=L A = ∫_(0,1) q^(-d-1)(1−q^N)(1−q²)
                        [Φ_s(x)−Φ_s(y)] dw_p(q) ≥0.

The last identity is the original positive finite-slab interpolation formula (2) of R111. It is already justified by pointwise extension before integration, and kills static q=1, null q=0, all finite short-time contacts; no unrestricted finite DC mass is assumed.

For h=−log q∈(0,1], q≥e^-1, so s=4sinh²(h/2) is between c h² and C h²; 1−q²≥c h. At sufficiently small W, y≤c/2, hence P_s(y)≥c_m>0 uniformly on h≤1. Each factor decreases in v and is positive, so P_s(x)≥P_s(y). Therefore

    Φ_s(x)−Φ_s(y)
      ≥ P_s(y) [(s+x)^(-1)−(s+y)^(-1)]
      = P_s(y) (y−x)/[(s+x)(s+y)]
      ≥ c_m W²/(h+W)^4.                                         (1)

Since q^(-d-1)≥1, obtain the exact positive weight comparison for the **true finite original thermal measure**

    I_N(W,p):= ∫_{0<h≤1} (1−e^(−Nh)) h W^4/(h+W)^4 dw_p(e^(−h))
        ≤ C W² f(p).                                             (2)

Here dw_p(e^(−h)) abbreviates the pushforward of the positive actual w_p under h=−log q; no Jacobian formula or density assumption. Static endpoint h=0 contributes zero, null is outside. In particular on any fixed physical h∈[c₁W,C₁W] with W≥c₂/N the multiplier 1−exp(−Nh) is bounded below, so the same bound controls the **unweighted** cone integral restricted to that band. Without additional control of h≪1/N there is no claim removing this multiplier over the entire cone; it is the true finite AP thermal arcs, not a vacuum spectral measure. All inequalities survive a positive transverse test weight or common positive mass average of per-mass centered measures.

## 3. Actual finite lock with the correct W² hard debt

Use the exact R111 Eq.(4), with κ=sin²(2u_*)/sin²(u_*)→4, k=sin u_*, f=LA, g=LB/k², h'=LC/k⁴, and true Ward errors e₁,...,e₄ plus fixed hard-node interpolation differences E,F,G there. Thus

    κ f ≤ κ f−(1+κ)g+h'
      = −κe₁+e₂+e₃−e₄ + κE−(1+κ)F+G.

Combine with (2). The hard-node coefficients in E,F,G are O(W²) (differences of fixed separated Lagrange interpolation basis). If the actual normalized hard symbols for the three channel rosters after dividing by k²,k⁴ are uniform polyβ on soft transverse |p|≤C W, their respective E,F,G pointwise cost O(W² polyβ). In particular the transverse normalized-lattice L¹ is O(W⁵ polyβ); converting that L¹ estimate to a width-W physical profile of unit mass and sup ≤C W^-3 in normalized lattice units costs W^-3. A pointwise bound itself works for any positive unit-mass weighting, while unit integral alone does not imply the profile supremum. Equation (2) then multiplies by W², so the **hard contribution alone to the thermal cone** is O(W⁴ polyβ). This is precisely the finite native analogue of the donor hole-to-cone W² gain; no extra W² is owed merely by that hard interpolation mechanism, once the complete actual hard symbol estimate is provided. R113 magnetic/one-cut Casimir and R114 kinetic/coherent-pair hard results supply their individual volumes, not the whole stress. There is no inequality bounding the complete stress cone by those individual sector cones without matching actual mixed/collision operators and the full Ward lock.

The decisive unpaid terms remain the genuine native noncontact e_j (V/E, symmetrized complete source divergence, mixing and displacement), and hard nodes of the rest of the actual stress (full electric and fermionic multislab clovers, Haar) with their genuine contacts. Direct loop and compact contact clearing were separate R111–113 steps. Need actual pointwise or normalized physical-source Ward bound O(W² polyβ) in the hole, and a common admitted hierarchy/volume limit to compare to the donor; no assumption that the finite strict subpole law is that hierarchy. Equation (2) is not a bound on the cone alone without f or the exact lock. No G/score/route change.
