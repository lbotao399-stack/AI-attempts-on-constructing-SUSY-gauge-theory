import YM.Next.STATIONARY.OneLoop.MomentumIntegral

/-! Real-centered complex neighborhoods for October's gauge and ghost tabs.
The momentum norm is the supremum of the four complex coordinate norms. -/
set_option autoImplicit false
noncomputable section
namespace YM.OctoberShell
open Function Filter Lattice RG Wilson Exterior Precision Bloch Laurent Stationary Matrix Finset Metric
open scoped Matrix Topology BigOperators ComplexConjugate

/-- Range of the actual regulated momentum weight at a real center. -/
theorem real_center_weight {x : Momentum} {μ : ℝ} (hx : star x = x)
    (hm : 0 < μ) (hm' : μ ≤ 1) :
    0 < Real.sqrt (pebWeight x μ) ∧ Real.sqrt (pebWeight x μ) ≤ 5 ∧
    shadeK x ≤ Real.sqrt (pebWeight x μ) ∧ μ^2 ≤ pebWeight x μ := by
  have hc (i : Axis) : ‖Exterior.q x i‖ ≤ 2 := by
    unfold Exterior.q
    apply (norm_sub_le ..).trans
    rw [← factor, mode_real _ (step i) hx, norm_one]; norm_num
  have hs : shadeK x ^ 2 ≤ 16 := by
    unfold shadeK
    rw [show ground x = x from axes_of_real hx, slug_sq]
    calc
      _ ≤ ∑ _ : Axis, (2:ℝ)^2 := sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hc i) 2
      _ = 16 := by simp; norm_num
  refine ⟨Real.sqrt_pos.2 (peb_pos _ hm), (Real.sqrt_le_iff).2 ⟨by norm_num, ?_⟩,
    ?_, ?_⟩
  · unfold pebWeight; nlinarith [pow_le_pow_left₀ hm.le hm' 2]
  · calc
      _ = Real.sqrt (shadeK x ^ 2) := (Real.sqrt_sq (slug_nonneg _)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by unfold pebWeight; linarith [sq_nonneg μ])
  · unfold pebWeight; linarith [sq_nonneg (shadeK x)]

private lemma centered_q {x z : Momentum} (hx : star x = x) (dist : ‖z-x‖ ≤ 1) :
    slug (Exterior.q z) ≤ shadeK x + 4 * ‖z-x‖ := by
  have h := (slug_plus (Exterior.q z - Exterior.q x) (Exterior.q x)).trans
    (add_le_add (qCost hx dist) le_rfl)
  rw [sub_add_cancel] at h
  simpa only [shadeK, show ground x = x from axes_of_real hx, add_comm] using h

/-- The regulator denominator and the two lattice gradients on the full complex
polydisc about a real endpoint, with a scale chosen before the mass. -/
theorem centered_regulator_bounds {x z : Momentum} {μ : ℝ} (hx : star x = x)
    (hm : 0 < μ) (hm' : μ ≤ 1)
    (hz : ‖z-x‖ ≤ Real.sqrt (pebWeight x μ)/64) :
    pebWeight x μ / 2 ≤ ‖soda μ z‖ ∧ ‖satin μ z‖ ≤ 512 * μ^2 ∧
    slug (Exterior.q z) ≤ 2*Real.sqrt (pebWeight x μ) ∧
    slug (Exterior.q (-z)) ≤ 2*Real.sqrt (pebWeight x μ) := by
  let h := Real.sqrt (pebWeight x μ)
  obtain ⟨hp,cap,sh,hm2⟩ := real_center_weight hx hm hm'
  have hs : h^2 = pebWeight x μ := Real.sq_sqrt (peb_pos _ hm).le
  change ‖z-x‖ ≤ h/64 at hz
  have small : ‖z-x‖ ≤ 1 := by dsimp [h] at hz; linarith
  have hneg : star (-x) = -x := by rw [star_neg,hx]
  have negdist : ‖-z - -x‖ = ‖z-x‖ := by rw [neg_sub_neg,norm_sub_rev]
  have qpos := centered_q hx small
  have qneg := centered_q hneg (negdist.symm ▸ small)
  rw [negdist,shadeK_neg] at qneg
  change shadeK x ≤ h at sh
  have q1 : slug (Exterior.q z) ≤ 2*h := by linarith [norm_nonneg (z-x)]
  have q2 : slug (Exterior.q (-z)) ≤ 2*h := by linarith [norm_nonneg (z-x)]
  have dx := qCost hx small
  have dy := qCost hneg (negdist.symm ▸ small)
  rw [negdist] at dy
  have qx : slug (Exterior.q (-x)) = shadeK x := by
    rw [quanta hx,slug_star]; unfold shadeK; rw [show ground x = x from axes_of_real hx]
  have delta := slash (Exterior.q (-z)) (y:=Exterior.q z) (Exterior.q (-x)) (Exterior.q x)
  rw [qx] at delta
  have diff : ‖stone z - stone x‖ ≤ (4*‖z-x‖)*(2*h) + h*(4*‖z-x‖) :=
    delta.trans (add_le_add (mul_le_mul dy q1 (slug_nonneg _) (by positivity))
      (mul_le_mul sh dx (slug_nonneg _) (by positivity [hp])))
  have center : ‖soda μ x‖ = pebWeight x μ := by
    unfold soda pebWeight; rw [stone_real hx, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have variation := norm_sub_norm_le (soda μ x) (soda μ z)
  rw [center,norm_sub_rev,soda,soda,add_sub_add_right_eq_sub] at variation
  have lower : pebWeight x μ / 2 ≤ ‖soda μ z‖ := by
    change pebWeight x μ - ‖soda μ z‖ ≤ _ at variation
    have bound := mul_le_mul_of_nonneg_right hz (show 0 ≤ h from hp.le)
    nlinarith only [diff,variation,hs,bound,sq_nonneg h]
  have safe : 0 < ‖soda μ z‖ := (half_pos (peb_pos x hm)).trans_le lower
  have price : ‖damp μ z‖ ≤ 2 := by
    rw [damp,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hm.le,norm_inv,
      ← div_eq_mul_inv,div_le_iff₀ safe]; linarith
  refine ⟨lower,?_,q1,q2⟩
  rw [satin,norm_mul,norm_pow,norm_pow,Complex.norm_real,Real.norm_of_nonneg hm.le]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) price 9) (sq_nonneg μ)).trans_eq (by ring)

private lemma product_cap {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {U : CompM α β} {V : CompM β γ} {A B : ℝ} (u : vflux U ≤ A) (v : vflux V ≤ B) :
    vflux (U*V) ≤ A*B :=
  (flux_power ..).trans (mul_le_mul u v (flux_nonneg _) ((flux_nonneg _).trans u))

private lemma scalar_cap {α : Type} [Fintype α] [DecidableEq α] (v : ℂ) :
    vflux (v • (1 : CompM α α)) ≤ ‖v‖ := by
  rw [flux_cost]; exact mul_le_of_le_one_right (norm_nonneg _) flux_one

private lemma regulated_smooth {μ : ℝ} {z : Momentum} (h : soda μ z ≠ 0) :
    DifferentiableAt ℂ (satin μ) z := by
  unfold satin damp
  refine (differentiableAt_const _).mul (((differentiableAt_const _).mul
    (DifferentiableAt.inv (h:=soda μ) ?_ h)).pow 9)
  unfold soda stone dotProduct Exterior.q; fun_prop

private lemma local_stability {α : Type} [Fintype α] [DecidableEq α]
    {F : Momentum → CompM α α} {x z : Momentum} {r h A e d : ℝ}
    (hr : 0 < r) (hh : 0 < h) (he : 0 < e) (hA : 0 ≤ A)
    (hol : ∀ u ∈ ball x (r*h), BillD F u)
    (upper : ∀ u ∈ ball x (r*h), vflux (F u) ≤ A*h^2)
    (center : Stable (F x) (e*h^2))
    (hd : d ≤ r/4) (balance : 4*A*d ≤ e*r)
    (mem : z ∈ ball x (d*h)) :
    IsUnit (F z).det ∧ BillD (fun u => (F u)⁻¹) z ∧ vflux (F z)⁻¹ ≤ (2/e)/h^2 := by
  have H := mem
  rw [mem_ball,dist_eq_norm] at H
  have inner : z ∈ ball x (r*h/2) := by
    rw [mem_ball,dist_eq_norm]; nlinarith [mul_le_mul_of_nonneg_right hd hh.le]
  have smooth := hol z (ball_subset_ball (by nlinarith [mul_pos hr hh]) inner)
  have variation := contour_matrix (mul_pos hr hh) hol upper inner
  have cost : A*h^2/(r*h/2)*‖z-x‖ ≤ e*h^2/2 := by
    calc
      _ ≤ A*h^2/(r*h/2)*(d*h) := mul_le_mul_of_nonneg_left H.le (by positivity)
      _ = (4*A*d/r)*h^2/2 := by field_simp; ring
      _ ≤ e*h^2/2 := by gcongr; exact (div_le_iff₀ hr).mpr balance
  have safe := (center.cove variation).mono (show e*h^2/2 ≤ e*h^2 - _ by linarith)
  have pos : 0 < e*h^2/2 := by positivity
  exact ⟨safe.safe pos, smooth.take (safe.safe pos), (safe.bill pos).trans_eq (by field_simp)⟩

/-- October's regulated unfurled gauge and ghost matrices have analytic inverses
on a common momentum-dependent ball. The radius coefficient and the inverse
price are selected before the bed, real center and infrared mass. -/
theorem centered_gauge_ghost_inverses (G : Gauge) {σ A ε : ℝ}
    (hσ : 0 < σ) (hA : 0 ≤ A) (he : 0 < ε) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ (B : Bed) (w : Clip) (D : ℝ),
      B.metric.strip σ A → (∀ n, Floor B w n ε D) →
      ∀ (μ : ℝ), 0 < μ → μ ≤ 1 → ∀ (x : Momentum), star x = x →
      ∀ z ∈ ball x (d*Real.sqrt (pebWeight x μ)),
      (IsUnit (dais G μ B z).det ∧ BillD (fun u => (dais G μ B u)⁻¹) z ∧
        vflux (dais G μ B z)⁻¹ ≤ C/pebWeight x μ) ∧
      (IsUnit (throneF G μ z).det ∧ BillD (fun u => (throneF G μ u)⁻¹) z ∧
        vflux (throneF G μ z)⁻¹ ≤ C/pebWeight x μ) := by
  let r := min (1/64:ℝ) (σ/8)
  let e := min ε 1 / 2^10
  let K := (2*pageTax G 1)^2*(fest (Loc G 2) (Loc G 2)*A) + (2*pageTax G 0)^2 + 516
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have ep : 0 < e := div_pos (lt_min he zero_lt_one) (by norm_num)
  have tax (i : ℕ) : 0 ≤ pageTax G i := mul_nonneg fest_pos (by norm_num)
  have mf : 0 ≤ fest (Loc G 2) (Loc G 2)*A := mul_nonneg fest_pos hA
  have large : 516 ≤ K := by
    dsimp [K]
    linarith [mul_nonneg (sq_nonneg (2*pageTax G 1)) mf, sq_nonneg (2*pageTax G 0)]
  have hK : 0 < K := by linarith
  let d := min (r/4) (e*r/(4*K))
  have dp : 0 < d := lt_min (by positivity) (by positivity)
  have balance : 4*K*d ≤ e*r := by
    have H := (le_div_iff₀ (show 0 < 4*K by positivity)).mp (min_le_right (r/4) (e*r/(4*K)))
    rw [mul_comm (4*K) d]; exact H
  refine ⟨d,2/e,dp,by positivity,?_⟩
  intro B w D metric floor μ hm hm' x hx z hz
  let h := Real.sqrt (pebWeight x μ)
  obtain ⟨hh,hcap,_,mass⟩ := real_center_weight hx hm hm'
  have hs : h^2 = pebWeight x μ := Real.sq_sqrt (peb_pos x hm).le
  change 0 < h at hh
  change h ≤ 5 at hcap
  have data (u : Momentum) (hu : u ∈ ball x (r*h)) :
      u ∈ strip σ ∧ soda μ u ≠ 0 ∧ ‖satin μ u‖ ≤ 512*h^2 ∧
      slug (Exterior.q u) ≤ 2*h ∧ slug (Exterior.q (-u)) ≤ 2*h := by
    have fits : r*h ≤ σ := by
      have bound := mul_le_mul (min_le_right (1/64:ℝ) (σ/8)) hcap hh.le (by positivity)
      dsimp [r]; linarith
    have small : ‖u-x‖ ≤ h/64 := by
      rw [mem_ball,dist_eq_norm] at hu
      have bound := mul_le_mul_of_nonneg_right (min_le_left (1/64:ℝ) (σ/8)) hh.le
      change ‖u-x‖ < min (1/64:ℝ) (σ/8)*h at hu
      linarith
    obtain ⟨s,sa,q₁,q₂⟩ := centered_regulator_bounds hx hm hm' small
    exact ⟨air_ride hx (ball_subset_ball fits hu),
      norm_pos_iff.mp ((half_pos (peb_pos x hm)).trans_le s),by linarith,q₁,q₂⟩
  have tabs (u : Momentum) (hu : u ∈ ball x (r*h)) :
      (BillD (dais G μ B) u ∧ vflux (dais G μ B u) ≤ K*h^2) ∧
      (BillD (throneF G μ) u ∧ vflux (throneF G μ u) ≤ K*h^2) := by
    obtain ⟨strip,den,sat,qa,qb⟩ := data u hu
    have ds := regulated_smooth den
    have scalar (α : Type) [Fintype α] [DecidableEq α] :
        BillD (fun v => satin μ v • (1 : CompM α α)) u :=
      fun _ _ => ds.mul (differentiableAt_const _)
    have pg (i : ℕ) := (page_tax (G:=G) u i).trans (mul_le_mul_of_nonneg_left qa (tax i))
    have ng (i : ℕ) := (page_tax (G:=G) (-u) i).trans (mul_le_mul_of_nonneg_left qb (tax i))
    have nt (i : ℕ) : vflux ((pageD G i (-u))ᵀ) ≤ pageTax G i*(2*h) := by
      rw [back_flux]; exact ng i
    have rg := product_cap (product_cap (nt 1) (fareH (G:=G) strip metric hA)) (pg 1)
    have grad := product_cap (pg 0) (nt 0)
    have gauge := (flux_plus _ _).trans (add_le_add
      ((flux_plus _ _).trans (add_le_add rg grad))
      ((scalar_cap (α:=Loc G 1) (satin μ u)).trans sat))
    have bare := ((rug_played (G:=G) B metric hσ).amounts
      ((page_linen 0).forge ((page_linen 0).reverse))).shape strip
    have ds' : DifferentiableAt ℂ stone u := by unfold stone dotProduct Exterior.q; fun_prop
    have ghost := (scalar_cap (α:=Loc G 0) (throne μ u)).trans ((norm_add_le ..).trans
      (add_le_add ((slug_dot ..).trans (mul_le_mul qb qa (slug_nonneg _) (by positivity))) sat))
    refine ⟨⟨bare.plus (scalar _),gauge.trans ?_⟩,
      ⟨fun _ _ => (ds'.add ds).mul (differentiableAt_const _),ghost.trans ?_⟩⟩
    · dsimp [K]; nlinarith only [sq_nonneg h]
    · nlinarith only [mul_le_mul_of_nonneg_right large (sq_nonneg h)]
  have gauge := stable_real (fun v => dais_floor (G:=G) hx w B hm v metric hσ floor he)
  have ghost := stable_real (fun v => throne_floor (G:=G) v hx hm)
  have smaller : e ≤ (1:ℝ)/2^10 := by dsimp [e]; gcongr; exact min_le_right ..
  have ghost' : Stable (throneF G μ x) (e*h^2) := ghost.mono (by
    rw [hs]; exact mul_le_mul_of_nonneg_right smaller (peb_pos x hm).le)
  rw [← hs] at gauge
  obtain ⟨u,s,v⟩ := local_stability hr hh ep hK.le (fun a ha => (tabs a ha).1.1)
    (fun a ha => (tabs a ha).1.2) gauge (min_le_left ..) balance hz
  obtain ⟨u',s',v'⟩ := local_stability hr hh ep hK.le (fun a ha => (tabs a ha).2.1)
    (fun a ha => (tabs a ha).2.2) ghost' (min_le_left ..) balance hz
  exact ⟨⟨u,s,hs ▸ v⟩,⟨u',s',hs ▸ v'⟩⟩

/-- The bounded inverse matrices extend the physical gauge and ghost inverse
germs. The original HouseWord strip may depend on the infrared regulator. -/
theorem physical_inverse_germs {G : Gauge} {B : Bed} {w : Clip} {T : KindF G}
    {D ε t A μ : ℝ} (house : HouseWord G B w D ε t A μ T) {x : Momentum}
    (hx : star x = x) :
    (massif G μ T).coupon =ᶠ[𝓝 x] (fun u => (dais G μ B u)⁻¹) ∧
    (coring G μ).coupon =ᶠ[𝓝 x] (fun u => (throneF G μ u)⁻¹) := by
  have near := (Work.F07.stripOpen t).mem_nhds (Work.F07.realStrip t house.pos hx)
  constructor
  · filter_upwards [near] with z hz
    unfold Film.coupon; rw [house.pact z hz]
  · filter_upwards [near] with z hz
    unfold Film.coupon
    rw [flakeTabs house.amount.1 house.amount.2 z (fun i => (hz i).trans_le house.phase)]

private lemma germ_cauchy {α : Type} [Fintype α] [DecidableEq α]
    {P Q : Momentum → CompM α α} {x v : Momentum} {R K : ℝ}
    (hR : 0 < R) (hv : ‖v‖ ≤ 1) (germ : P =ᶠ[𝓝 x] Q)
    (cap : ∀ z ∈ ball x R, BillD Q z ∧ vflux (Q z) ≤ K)
    (n : ℕ) (i j : α) :
    ‖iteratedDeriv n (fun t : ℂ => P (x+t • v) i j) 0‖ ≤ n.factorial*K/(R/2)^n := by
  let line (t : ℂ) := x+t • v
  have hol : Differentiable ℂ line := by unfold line; fun_prop
  have at_zero : Tendsto line (𝓝 0) (𝓝 x) := by simpa [line] using hol.continuous.continuousAt (x:=0) |>.tendsto
  have eq_at : (fun t => P (line t) i j) =ᶠ[𝓝 0] (fun t => Q (line t) i j) :=
    (germ.comp_tendsto at_zero).fun_comp (fun M => M i j)
  rw [show (fun t : ℂ => P (x+t • v) i j) = (fun t => P (line t) i j) from rfl,
    eq_at.iteratedDeriv_eq n]
  have inside (t : ℂ) (ht : t ∈ closedBall 0 (R/2)) : line t ∈ ball x R := by
    rw [mem_closedBall,dist_zero_right] at ht
    rw [mem_ball,dist_eq_norm]; simp only [line,add_sub_cancel_left,norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans_lt (by linarith)
  have diff (t : ℂ) (ht : t ∈ closedBall 0 (R/2)) :
      DifferentiableAt ℂ (fun s => Q (line s) i j) t :=
    ((cap _ (inside t ht)).1 i j).comp t (hol t)
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (half_pos hR)
    ⟨fun t ht => (diff t (ball_subset_closedBall ht)).differentiableWithinAt,
     fun t ht => (diff t (closure_ball_subset_closedBall ht)).continuousAt.continuousWithinAt⟩
    (fun t ht => (flux_tilt _ i j).trans (cap _ (inside t (sphere_subset_closedBall ht))).2)

/-- All complex directional derivatives at real momentum of the ACTUAL two
physical propagators. The width of the tab identification may shrink with
the regulator. The constants controlling the derivatives are fixed first. -/
theorem physical_propagator_derivatives (G : Gauge) {σ A ε : ℝ}
    (hσ : 0 < σ) (hA : 0 ≤ A) (he : 0 < ε) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ (B : Bed) (w : Clip) (D t E μ : ℝ) (T : KindF G),
      B.metric.strip σ A → HouseWord G B w D ε t E μ T →
      ∀ x : Momentum, star x = x → ∀ v : Momentum, ‖v‖ ≤ 1 → ∀ n : ℕ,
      let price := n.factorial * (C/pebWeight x μ) / (d*Real.sqrt (pebWeight x μ))^n
      (∀ i j, ‖iteratedDeriv n (fun s : ℂ => (massif G μ T).coupon (x+s • v) i j) 0‖ ≤ price) ∧
      (∀ i j, ‖iteratedDeriv n (fun s : ℂ => (coring G μ).coupon (x+s • v) i j) 0‖ ≤ price) := by
  obtain ⟨d,C,hd,hC,inv⟩ := centered_gauge_ghost_inverses G hσ hA he
  refine ⟨d/2,C,half_pos hd,hC,?_⟩
  intro B w D t E μ T metric house x hx v hv n
  have caps := inv B w D metric house.lower μ house.amount.1 house.amount.2 x hx
  have eqs := physical_inverse_germs house hx
  have hr := mul_pos hd (Real.sqrt_pos.2 (peb_pos x house.amount.1))
  have radius : d*Real.sqrt (pebWeight x μ)/2 = (d/2)*Real.sqrt (pebWeight x μ) := by ring
  constructor
  · intro i j
    simpa only [radius] using germ_cauchy hr hv eqs.1 (fun z hz => (caps z hz).1.2) n i j
  · intro i j
    simpa only [radius] using germ_cauchy hr hv eqs.2 (fun z hz => (caps z hz).2.2) n i j

#print axioms real_center_weight
#print axioms centered_regulator_bounds
#print axioms centered_gauge_ghost_inverses
#print axioms physical_inverse_germs
#print axioms physical_propagator_derivatives
end YM.OctoberShell
