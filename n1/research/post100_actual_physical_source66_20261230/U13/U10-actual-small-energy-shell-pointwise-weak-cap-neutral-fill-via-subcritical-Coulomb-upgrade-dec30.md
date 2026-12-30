# Actual small-energy shell: quantitative pointwise weak-cap neutral fill via local subcritical Coulomb upgrade

Research contribution (U13). Genuine deterministic strengthening of NP acb critical shell gauge (same original fundamental SU2 exact-edge interpolation/local Uhlenbeck and shifted-edge/ribbon recovery). The original acb gives L4 chord sum and qualitative sup smallness from total shell E→0, insufficient alone for polynomially many true short-prefix predictor amplifications. Here retain a true pointwise raw plaquette bound ζ→0 as well as total E, and obtain polynomial sup control. This is on a genuinely buffered fixed-shape ratio shell (not an arbitrary thin collar), actual original raw links; no new probability law, global gauge theorem or index occurrence. Uses standard fixed-domain Dirichlet W^{-1,p}→W^{1,p}_0 estimate for 1−Δ and Sobolev, and the same original local p=2 Uhlenbeck theorem already used by acb.

## 1. Same exact interpolation and local Coulomb forms

Take the true buffered microscopic cubic shell of radius R and mesh h=1/R in scaled fixed-size shell coordinates of acb. Its genuine raw fundamental Wilson action E=sum r_p²/2→0, and additionally max actual needed plaquette chord ≤ζ on the complete interpolation pads. The original local exact-edge quaternionic bundle interpolation of acb/Yuan uses only actual cell corner transports, with pointwise curvature bound by that cell's true local max chord:
   ||F||_2 <= C E^(1/2),    ||F||_infty <= C ζ h^-2.
Consequently for any fixed p∈(2,4), writing α=1−2/p∈(0,1/2) and q=4p/(4−p)>4,
   ||F||_p <= C E^(1/p) (ζ h^-2)^α.                           (1)
On the finite genuine shell also E≤C ζ² h^-4 (actual fixed face incidence and fixed shape), so the RHS of (1) dominates E^(1/2) up to fixed C. No smoothness of the raw lattice interpolation at scales below the unit mesh is assumed beyond original exact construction.

Use the very same acb fixed finite good cover by Euclidean balls and true local Coulomb gauges on those balls. Small E ensures each local A satisfies d* A=0, F=dA+A∧A, with ||A||_{W1,2}≤C E^(1/2), hence ||A||_4 small. We now derive the needed L^q estimate on smaller fixed balls WITHOUT asserting a higher p Uhlenbeck theorem with unverified small Lp curvature.

## 2. Subcritical upgrade by actual first-order Hodge equation

In any one local Coulomb chart choose a fixed smooth cutoff χ compact inside its ball, equal to one on the smaller compact chart used in the fixed cover. Put u=χ A extended by zero to a slightly larger FIXED Euclidean Dirichlet ball, extend coefficient A by zero outside its original local ball in the perturbation term (only values on support of u matter). In distributions,
   d u = χ F − A∧u + dχ∧A,
   d* u = − i_{dχ} A
with orientation/sign convention immaterial for estimates, and u∈W^{1,2}_0. The exact Hodge identity on Euclidean component one-forms gives
   (1−Δ)u = u + d*(χ F−A∧u+dχ∧A) + d(−i_{dχ}A)
with consistent standard Laplacian sign. The 'u' on the RHS is the KNOWN original cutoff Coulomb form, in L^4 and hence L^p on this fixed ball. Treat every term except A∧u as this given forcing. The standard fixed-ball Dirichlet inverse R=(1−Δ)^−1 maps W^{-1,p} to W^{1,p}_0; the actual linear perturbation on u satisfies
   ||R d*(A∧w)||_{W1,p} <= C_p ||A||_4 ||w||_q
                         <= C'_p ||A||_4 ||w||_{W1,p},
since 1/p=1/4+1/q exactly. For fixed p this is ≤1/2 at sufficiently small E, without demanding small ||F||_p. The same argument at p=2 uses q=4. Solve the affine equation by contraction on W^{1,p}_0. On this bounded ball W^{1,p}_0⊂W^{1,2}_0, so uniqueness of the original p=2 perturbation equation identifies the new solution with the actual u already given. This is a genuine regularity upgrade, not applying the estimate to an unknown already-W1,p quantity. The forcing bound gives
   ||u||_{W1,p} <= C_p (||F||_p+||A||_4)
                  <= C_p E^(1/p)(ζ h^-2)^α.
Sobolev yields on each smaller local Coulomb chart
   ||A||_q <= C_p E^(1/p)(ζ h^-2)^α.                          (2)
All chart/cutoff constants independent R,E,ζ on the original fixed shell shape. No p>=4 Sobolev claim or sup norm from a W1,4 endpoint.

## 3. Same acb gauge patch and common q-th shifted edge sampling

The actual acb local-to-global patching of the fixed shell already yields true local transitions g_ij uniformly close constants after fixed cocycle trivialization, small ∇g in L4, and exact gauge transition differential ∂g=g A_j−A_i g. Since g unitary, (2) now also bounds its L^q derivative on the required smaller chart overlaps. Patch by exactly acb's finite partition of unity and polar normalization of nearby unit quaternion frames. Its change derivative contains the bounded transition derivative and the fixed partition derivative times the transition deviation O(E^1/2), which is bounded by the RHS(1) as above. Thus the same actual patched global frame (on the intended buffered middle shell, not arbitrary topology) has both
   ||A_global||_4 <= C E^(1/2),
   ||A_global||_q <= C_p E^(1/p)(ζ h^-2)^α.                   (3)
No need to claim the original Coulomb frame is now pointwise smooth on the fixed ORIGINAL edges. Continue using the acb common shifted sampling, where the actual W1,4/ACL frame is sufficient.

For one common shift ξ∈[0,h]^4, evaluate actual original smooth connection transport between shifted vertices in the patched frame. Almost every common shift has all the genuine finite axis-edge ACL identities. For the shifted link chord v_e(ξ), unitary ODE, Jensen with exponent q and exact Fubini as in acb give
   E_ξ sum_e v_e(ξ)^q
       <= C_q h^{q-4} ||A_global||_q^q.
Indeed each line integral power costs h^{q-1}, uniform shift volume h^-4, and time integration over one edge contributes h after summing disjoint true coordinate cells. Therefore
   (expected q sum)^(1/q) <= C h^{1-4/q} ||A_global||_q
                            <= C_p E^(1/p) ζ^α.               (4)
The last equality of h powers is essential: 4/q=4/p−1, so 1−4/q=2−4/p=2α exactly. In parallel the original fourth-power estimate gives E_ξ sum v_e^4 <= C E². By ordinary Markov twice select ONE common actual shift satisfying both with factor 4 (intersection positive measure, ACL full measure). No independent shifted links per edge.

Return to the ORIGINAL vertices and original edge holonomies by parallel transport of this chosen frame backward along the original smooth short segments (acb exact ribbon argument, not Sobolev trace along unshifted edges). For each original physical edge the ribbon holonomy error is at most C times max r_p on its fixed original local face halo, hence ≤Cζ; its fourth-power sum <=C E² by true finite incidence (same as acb). Consequently in this genuine same-original-field discrete gauge, actual principal real link logs A_e^disc exist for sufficiently late E,ζ and obey

   max_e |A_e^disc| <= C_p [ E^(1/p) ζ^α + ζ ] =: b_ζ,
   sum_e |A_e^disc|^4 <= C E².                                 (5)

All original needed shell/transition edges and finite pads included. This does not claim the selected proof gauge is an original prior radial frame or statistically independent; it is deterministic on the same field. No q-th ribbon bound needed beyond sup and original fourth sum.

## 4. Actual neutral-fill action AND curvature cap

Use the original acb/a56cf2 cutoff neutral fill: in this same discrete gauge on the shell replace link exp(A_e^disc) by exp(λ_e A_e^disc), true midpoint cutoff λ equal0 on inner collar and1 on outer, Lipschitz C/R=h. Set pure gauge inside, retain original raw exterior, undo the same frames. On transition plaquettes, the finite oriented BCH/triangle estimate yields the deterministic bound

   r_p(new) <= C (r_p(original) + h b_ζ + b_ζ²).
Indeed the signed first-order cutoff sum is common λ times old loop log plus differences of individual λ_e at most Ch times edge logs; BCH error is quadratic in the true link log max. All joins lie in genuine shell buffers; inside pure gauge and outside unchanged. The original acb L4 surgery energy estimate remains O(E) for its whole changed shell+interior rank halo, by (5). In addition, for late E<=1 and ζ<=1,

   max transition r_p(new) <= C_p( ζ + h ζ^α + ζ^(2α) ).         (6)

For R≥ζ^-α (or h≤ζ^α) this is O(ζ^(2α)). Since fixed p can be taken arbitrarily close to4 from below, exponent 2α can be any fixed value below1. Even without that radius relation the stated explicit hζ^α term must be kept. This is a quantitative pointwise admitted weak cap, not just o1 from small total energy, and does not require total shell E to vanish at a polynomial rate. The exact index comparison relative to this fill remains the original compact local theorem; no assertion its index difference is zero unless the actual action/charge certificate is checked.

In a genuine short near-micro primitive-good shell with ζ=β^-p0 and polynomial R, choose fixed p<4 and small prefix exponents so β^{C r} ζ^(2α)→0 (also pay the hζ^α term); then this proof-only neutral fill can lie inside a genuinely sufficiently weak cap for the actual fixed-local predictor amplification over O(logβ) steps. This is a possible deterministic input for transporting proof completions through a short history; the complete disjoint-core/shell geometry, actual neutral fill occurrence, raw-vs-proof matching, and any moving/fixed terminal physical observation source still need separate proofs. No original first-net repair substitution, no independent law, no full topology coverage or U1 grade.
