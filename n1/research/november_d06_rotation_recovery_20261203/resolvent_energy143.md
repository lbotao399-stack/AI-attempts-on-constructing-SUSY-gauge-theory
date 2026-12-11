# R143 — actual restricted resolvent gradients in the common constrained adjoint form

Original Wilson–Majorana D06 Issue #300 / evidence PR #303; operator Renko6626; native Dot root, distinct AI review. Input 41a17e049f56517b1c030b02245c9317ada14cea, frozen D06 acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2. Original compact, positive gap-matched representative at each real homogeneous strict inner-subpole mass; all-AP physical comparison unchanged. V=N⁴, β=4 log N at K=1, a=P/N, fixed P or joint P~sqrt N. No Codex, no new physical regulator, route, score, G or D06 closure.

**New actual supplier.** The R142 scalar source heat pairing comparison extends to a comparison of the **source resolvent vector itself in L² and its entire link gradient** on the genuine constrained adjoint law, with the same rare-event probability in the squared variational energy norm. In particular the actual zero-spatial-momentum bare one-form mass response of H3, and other normalized real source-gradient probes, can be read from the scalar Neumann resolvent of the common constrained form. No reflecting one-form boundary condition, component ergodicity, operator-norm comparison, or payment of higher shear currents follows.

## 1. Domain and exact variational interface

Inputs freshly pinned at the above parent: R141 `good_domain141.md` bbcd78327307c00b1669b5a4bc9eeeb2e4fec4d0 §§1–4, `good_review141.md` 6d73c0da2e392b5015241bb78a0f1bc83ab5fb9d; R142 `clock_moments142.md` a2a17e0e83922af8f7c2f4384b3c893bfd508152 §§1–4 and referee 7149ebee4b75894ef926acb9355ea66a0fd1002e; R134 `collective134.md` 97ad7d945335f44be0571344c4142ff9559f9e96 and `clip_entropy134.md` 910b34a068585baa255d1135b4571d86ac7204f4; actual R138 Hodge intertwining `shell138.md` 6bf754a651082b9ff57b44d850b4f1259549b767 (6),(7); R141 `hodge141.md` eea11f616385cf6e5717621754a39960232c3547 for the anchored zero mode. Use R142 normalized real delocalized Fourier (including zero) g=Σ h_x(q_c,x−Eμq_c,x), ||h||₂≤1, ||h||∞≤C/√V, on compact μ=μ_c. It is center blind. For now keep **the same** g on both domains; we handle separate centering explicitly afterwards.

On original compact product M of fundamental SU2 links let H=d*μd, stationary law μ. The true R141 open good set Ω consists of the original six-defect guard inequalities; its adjoint image A has the actual finite covering of constant degree with good sheets a single coset of flat center cochains. γ=π_*(μ|Ω), not the full projected marginal conditioned on its image. Both original μ and Ω are invariant under the flat center subgroup ker d₁. Consequently any original compact scalar resolvent of center-blind g is invariant under ker d₁: the group acts by measure/metric isometries commuting with the selfadjoint H and fixing g. Its restriction to Ω therefore descends to an H¹ function on A. This assertion is NOT global center blindness of the original heat-evolved source away from Ω; distinct bad lifts may differ.

R141 gives H_D,H_R on L²(γ), forms with same gradient bilinear expression, domains H_0¹(A), H¹(A) respectively. At fixed finite N weights are smooth positive with finite norm equivalence locally as in R141; no uniform geometry. For λ>0 define the energy inner products on each domain,
  E_λ(f,v)=∫[∇f·∇v+λ f v] d(its law),  ||f||_λ²=E_λ(f,f).
For λ>0 define **normalized** source solves
  F=λ(λ+H)^-1 g,  D=λ(λ+H_D)^-1 g_A,  R=λ(λ+H_R)^-1 g_A,
where g_A is inherited same mark restricted/descent, still centered under μ but not necessarily under γ. Descend F|Ω to F_A. At each finite N F belongs H¹, so does F_A by local isometry and positivity of μ(Ω). Denote r=μ(Ωᶜ). Exactly
  ||F_A||_(λ,γ)² = (1−r)^-1 ∫_Ω [|dF|²+λ F²] dμ ≤ (1−r)^-1 ||F||_(λ,μ)².         (1)
No need for gradient of hard boundary, nor estimate of traces on unknown boundary.

For any v∈H_0¹(A), first on C_c^∞(A) lift by π to Ω, extend by zero to all M. The lift of each compact support is compact in Ω: at fixed N π|Ω is a finite covering and proper over A (good sheets clopen relative to π^-1 A, R141), and the support closure inside A stays away from the boundary. Smoothly extended test belongs to H¹(M). By density in H_0¹ and exact conditioned energy relation (1) this remains true for all v in H_0¹, with normalization (1−r). Testing the actual original weak resolvent equation gives
  E_(λ,γ)(F_A,v)=λ<g_A,v>_γ, v∈H_0¹(A).
The same holds for D by definition and for R by its larger form domain. Hence D is the **energy-orthogonal projection of both F_A and R onto H_0¹(A)** for E_λ. Pythagoras, with the complete original weak energy identity, yields
  ||F_A−D||_(λ,γ)² = ||F_A||²−||D||²
           ≤ λ/(1−r) [<g,F>_μ−(1−r)<g_A,D>_γ],
  ||R−D||_(λ,γ)² = λ[<g_A,R>_γ−<g_A,D>_γ].                        (2)
In fact the first displayed upper bound has the exact missing positive energy term (independent reviewer refinement):
 λ[<g,F>_μ−(1−r)<g_A,D>_γ]
  = ∫_(Ωᶜ)(|dF|²+λ|F|²)dμ + (1−r)||F_A−D||²_(λ,γ).
This follows by decomposing the complete compact energy over Ω and its complement and the exact Pythagoras in γ; no unknown boundary integration. Thus the original discarded-region gradient energy is directly priced, even though only the source's value has a rare MGF. Both RHS nonnegative (second by variational domain inclusion). This is an energy projection statement, not a false assertion of Löwner ordering of killed/reflecting HEAT. It handles constants and any disconnected reflecting zero modes without spectral assumptions.

## 2. Authentic rare paired-source estimates yield squared strong comparison

Write b(t)=Pr_μ(τ_Ω≤t), including initial bad r, with original stationary diffusion. R141 proved b(t)≤C V polyβ (1+t)e^-6β+sp for any fixed polynomial time horizon, plus b≤1 trivially. In the actual killed identity,
  <g,e^-tH g>_μ−(1−r)<g_A,e^-tH_D g_A>_γ
       = Eμ[g(X₀)g(X_t)1_{τ≤t}].
No assumption that g and the boundary event are independent. Both endpoint submarginals dominated by original stationary law. R142 direct real source MGF log E exp(±θg)≤B_m θ²+sp up to θ∼√V/β, B_m≥1, selected B_m=O(β^1/3), separately centered historical E_m B_m=O(β^4/3), all-field sup C√V. Consequently any submeasure σ≤μ of mass d has
  ∫ g² dσ ≤ C_p B_m log N d + C V N^-p,
and the same for σ≤γ (r<1/2), by direct conditioning not transfer of unbounded exponentials. Apply 2|xy|≤x²+y² to actual rare pair:
  |<g,e^-tH g>_μ−(1−r)<g_A,D_t g_A>_γ|
       ≤ C_p B_m log N b(t)+CV N^-p.
Similarly R141 positive-cone, symmetric sub-Markov R_t−D_t has both marginals ≤γ and mass (b(t)−r)/(1−r); same RHS times constant. All at each mass first.

Define `e_λ` as any common upper of these two normalized resolvent differences (including the harmless factor (1−r)^-1 in (2)). For λ≥N^-C fixed C>0 integrate λe^-λt on [0,T], T=N^(C+1); use the actual polynomial-horizon exit bound. The tail t>T uses contractions and ∥g∥²≤C B_m (also in γ), so is sp. For any desired polynomial precision by choosing p in advance:
  e_λ ≤ C_p B_m polyβ V e^-6β (1+λ^-1)+O_p(N^-p).                 (3)
The extra log N is included in polyβ. For larger λ (including λ>1) the same argument works on this horizon. This is the actual normalized-source estimate; sp denotes errors budgeted before any fixed polynomial multipliers.

Combining (2) by triangle squared (or 2||u||²+2||v||²) gives the strong actual vector/gradient comparison
  ||F_A−R||²_(L²γ) + λ^-1 ||dF_A−dR||²_(L²γ) ≤ 4 e_λ.             (4)
Also ∫_(Ωᶜ)(|dF|²+λ|F|²)dμ≤Cλ e_λ. Combining with (4) and exact Ω normalization gives the whole-fundamental-space vector comparison ||dF−1_Ω π*dR||²_(L²μ) ≤ C λ e_λ; similarly ||F−1_Ω π*R||²_(L²μ)≤C e_λ. Here zero extension is only an L² covector/function; no assertion that the zero extension of the Neumann solve belongs H¹ or that its weak gradient is the zero extended covector. All forms here are scalar; dF_A is the true restriction of the original entire link covector via the local isometry, dR the weak Neumann gradient; no one-form boundary Hodge theorem or reflected SDE assumed. For separate centering at γ define R_c=R−γg_A. Since the Neumann semigroup preserves 1, this is exactly λ(λ+H_R)^-1(g_A−γg_A). Also γg_A=−Eμ[g1_(Ωᶜ)]/(1−r), so |γg_A|²≤C(B_m log N r²+CVN^-p), negligible within (3). One may also subtract γ F_A from F_A and compare both centered in γ: orthogonal removal of constant can only reduce the L² difference and leaves the gradient. The all-AP signed comparison of bounded original *raw* physical sources is unchanged; no signed diffusion of F or R.

## 3. Physical quantitative use and the real bare Hodge vector

At K=1, r≤polyβ N^-20+sp. For each selected or separately averaged mass, (4) says at λ≤1:
  ||F_A−R||₂² ≤ polyβ N^-20/λ+sp,
  ||dF_A−dR||₂² ≤ polyβ N^-20+sp.
These are squared quantities on the same genuine constrained law, not scalar correlation bounds. Multiply the first squared error by a^-2: with λ≥N^(-18+δ) fixed P or N^(-19+δ) joint, this is O(polyβ N^-δ)+sp. One need not assume spectral gaps at any λ or compare hard projection. A cross contraction against an arbitrary actual bounded-L² vector has only the square-root error; do not use the squared rate on a linear cross term. For arbitrary strict masses retain B_m in (3) or use old uniform sup price, not a uniform pressure-selected coefficient.

For the original R138 scalar/one-form pair on compact fundamental links, exact d intertwines the resolvent: d(λ+H)^-1 g=(λ+H1)^-1 dg on genuine gradient initial data, by integrating the true heat intertwining (also follows from weighted differential complex). Thus
  w_μ(λ)=(H1+λ)^-1 dg = λ^-1 dF.
This includes the actual bare zero-spatial-momentum v₀=dg₀ of R141/142 on the full anchored fibre (use translation invariant unit spatial zero mode). On Ω it descends as a covector, just as F does. From (4),
  ||w_μ(λ)|_Ω − λ^-1 dR||²_(L²γ) ≤ 4 e_λ/λ
         ≤ C B_m polyβ N^-20 (1+λ^-1)/λ+sp.                       (5)
For example at the longer selected R140 clocks, λ=1/T with T=s or t≤C a^(-4/3) polyβ, the error norm itself is O(polyβ N^-10 a^(-4/3))+sp on fixed or joint calendar, tiny even after any of the physically relevant a^-2 prices with bounded/polyβ norms. Similar estimate for every-mass extended clock with B_m retained. This is a real-positive resolvent at λ>0, not automatically the complex Hankel shear tensor, derivative J_i of the twisted H1, current contact, or a full one-form comparison. The constraints may have extra component zero modes; no need to kill them to prove (4); gradients annihilate all constants/component constants. Neither the original nor constrained neutral slow angular covariance is proved small. The new interface permits direct scalar energy/variational attempts at actual bare-gradient source resolvent without importing a boundary Hodge operator.

## 4. Verification boundary

The noncommuting positive finite forms and projection identities are exact algebra formalized/checkable separately. The original compact diffusion, actual boundary covering, Sobolev extension and physical rates are analytic using the immutable actual inputs; independently reviewed, not whole-program Lean. No D06 closure, G addition or scoring claim.

**Executed finite receipt (root).** `python3 -I -B verify_resolvent_energy143.py` passed nine freshly retrieved authentic source blobs, 128 exact rational finite variational circle projection and complement energy identities, 361 p=8/Young guards, 144 complex sector fixtures, eight source-gradient physical price and eight shear endpoint price checks. Native Lean 4.36/mathlib `lake env lean -t0 -DwarningAsError=true ResolventEnergy143.lean` passed eleven finite declarations, all standard propext/Classical.choice/Quot.sound and no sorryAx. Initial real instance failures corrected by importing the real analysis module, not suppressing lint. Distinct native mathematical and source audit `resolvent_energy_referee143.md` and separate exact checker passed including full discarded-region energy and same-law zero-extended covector estimate; analytical compact/Neumann interface is not formalized by the finite examples.
