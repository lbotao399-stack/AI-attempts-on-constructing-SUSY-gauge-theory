import OctoberFineStrip

set_option autoImplicit false
noncomputable section
namespace YM.OctoberShell
open Function Lattice RG Wilson Exterior Precision Bloch Laurent Stationary
open scoped BigOperators Topology

/-- Normalize the actual two opposite character legs by the number of sites. -/
theorem hessian_sample {G : Gauge} {m : Side} {F : Award G} {P : Link G m → ℝ}
    (award : Awards F P) (i : Loc G 1) (k : Site m) :
    beat P 0 2 ![relay (-k) i, relay k i] / (cents m : ℂ) =
      shop m (F i i (mon k)) := by
  rw [award i i (-k) k, if_pos (neg_add_cancel k)]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast (cents_pos (m:=m)).ne')

/-- The internal grid retains all winding modes of the joint analytic symbol. -/
theorem grid_windings {σ K : ℝ} {F : Momentum → Momentum → ℂ}
    (h : Firm σ K (starTrack F)) {m : Side} (k : Site m) :
    HasSum (fun x : Shift (Album Axis) =>
      if wrap m (x ∘ Sum.inr) = 0 then
        mode (mon k) (x ∘ Sum.inl) * market (starTrack F) 0 x else 0)
      (shop m (F (mon k))) := by
  classical
  have hs := h.width_pos
  have budget := h.1.issues h.2 (σ/4) (σ/4) (by positivity) (by positivity) (by linarith)
  let term := fun (x : Shift (Album Axis)) (q : Momentum) =>
    mode q (x ∘ Sum.inr) * (mode (mon k) (x ∘ Sum.inl) * market (starTrack F) 0 x)
  have sample (j : Site m) : HasSum (fun x => term x (mon j)) (F (mon k) (mon j)) := by
    let p := Sum.elim (mon k) (mon j)
    have hp : p ∈ strip (σ/4) := fun i => Sum.recOn (motive:=fun i => |(p i).im| < σ/4) i
      (Work.F07.realStrip _ (by positivity) (real_frequency k))
      (Work.F07.realStrip _ (by positivity) (real_frequency j))
    have he : F (mon k) (mon j) = Laurent.read (market (starTrack F) 0) p :=
      (h.1.paints h.2 p (fun i => (hp i).trans (by linarith))).symm
    rw [he]
    have series : HasSum (fun x => mode p x * market (starTrack F) 0 x)
        (Laurent.read (market (starTrack F) 0) p) :=
      (budget.series p (fun i => (hp i).le)).2.1.of_norm.hasSum
    convert series using 1
    funext x
    simp only [term, mode, Fintype.sum_sum_type, mul_add, Complex.exp_add,
      p, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    ring
  have H := shop_sum (f:=term) (F (mon k)) sample
  convert H using 1
  funext x
  have hx : shop m (term x) = shop m (fun q => mode q (x ∘ Sum.inr)) *
      (mode (mon k) (x ∘ Sum.inl) * market (starTrack F) 0 x) := by
    simp only [shop, term, Finset.sum_mul, mul_assoc]
  rw [hx, mode_on]
  split <;> simp

/-- Evaluation on an axial external momentum retains the corresponding
external Fourier coordinate, with the submission's centered lift. -/
theorem axial_mode {m : Side} (j : Site m) (x : Cover) :
    mode (mon (Pi.single (0 : Axis) (j 0) : Site m)) x =
      mode (mon j) (Pi.single (0 : Axis) (x 0)) := by
  unfold mode
  congr 2
  trans mon j 0 * (x 0 : ℂ)
  · rw [Finset.sum_eq_single (0 : Axis)]
    · simp [mon, reciprocal, Lattice.lift]
    · intro k _ hk
      simp [mon, reciprocal, Lattice.lift, Pi.single_eq_of_ne hk]
    · simp
  · symm
    rw [Finset.sum_eq_single (0 : Axis)]
    · simp
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · simp

/-- Axial discrete Fourier transform of the volume-normalized action Hessian.
The three dummy mesh coordinates give identical summands. -/
theorem hessian_alias {G : Gauge} {m : Side} {F : Award G} {P : Link G m → ℝ}
    {σ K : ℝ} (award : Awards F P) (i : Loc G 1)
    (h : Firm σ K (starTrack (F i i))) (u : ℤ) :
    HasSum (fun x : Shift (Album Axis) =>
      if wrap m (x ∘ Sum.inr) = 0 ∧ (x (.inl 0) : Per m) = (u : Per m) then
        market (starTrack (F i i)) 0 x else 0)
      ((cents m : ℂ)⁻¹ * ∑ j : Site m,
        let k : Site m := Pi.single (0 : Axis) (j 0)
        mode (mon j) (-Pi.single (0 : Axis) u) *
          (beat P 0 2 ![relay (-k) i, relay k i] / (cents m : ℂ))) := by
  classical
  let z (x : Shift (Album Axis)) : Cover := -Pi.single (0 : Axis) u +
    Pi.single (0 : Axis) (x (.inl 0))
  let term (x : Shift (Album Axis)) (q : Momentum) :=
    if wrap m (x ∘ Sum.inr) = 0 then mode q (z x) * market (starTrack (F i i)) 0 x else 0
  have sample (j : Site m) :
      HasSum (fun x => term x (mon j))
        (mode (mon j) (-Pi.single (0 : Axis) u) *
          shop m (F i i (mon (Pi.single (0 : Axis) (j 0) : Site m)))) := by
    have H := (grid_windings h (Pi.single (0 : Axis) (j 0) : Site m)).mul_left
      (mode (mon j) (-Pi.single (0 : Axis) u))
    convert H using 1 <;> try rfl
    funext x
    by_cases hx : wrap m (x ∘ Sum.inr) = 0
    · simp only [term, if_pos hx, z, mode_shift, axial_mode, Function.comp_apply, mul_assoc]
    · simp [term, hx]
  have H := (hasSum_sum (s:=Finset.univ) (fun j _ => sample j)).mul_left (cents m : ℂ)⁻¹
  simp_rw [hessian_sample award]
  convert H using 1 <;> try rfl
  funext x
  change _ = shop m (term x)
  have hz : wrap m (z x) = 0 ↔ (x (.inl 0) : Per m) = (u : Per m) := by
    constructor
    · intro he
      have h0 := congr_fun he (0 : Axis)
      symm
      simpa [z, wrap, neg_add_eq_zero] using h0
    · intro he
      funext k
      by_cases hk : k = 0
      · subst k; simp [z, wrap, he]
      · simp [z, wrap, Pi.single_eq_of_ne hk]
  by_cases hx : wrap m (x ∘ Sum.inr) = 0
  · simp only [term, true_and, hx, if_true]
    rw [show shop m (fun q => mode q (z x) * market (starTrack (F i i)) 0 x) =
      shop m (fun q => mode q (z x)) * market (starTrack (F i i)) 0 x by
        simp only [shop, Finset.sum_mul, mul_assoc], mode_on]
    by_cases he : wrap m (z x) = 0 <;> simp_all
  · simp [term, hx, shop]

/-- The winding and external congruence restrictions for the actual logarithmic
gauge and ghost determinants used in the October supplier. -/
theorem pole_test_alias {G : Gauge} {m : Side} {B : Bed} {p : Clip} {R : PathData G}
    {T : KindF G} {D ε σ C μ τ A Λ : ℝ} (house : HouseWord G B p D ε σ C μ T)
    (ticket : Ticket T (fineFlare p R (m:=m))) (bounds : R.Bounds p τ A Λ)
    (attached : Attached B R) (sworn : Bid.Sworn B m G) (i : Loc G 1) (u : ℤ) :
    HasSum (fun x : Shift (Album Axis) =>
      if wrap m (x ∘ Sum.inr) = 0 ∧ (x (.inl 0) : Per m) = (u : Per m) then
        market (starTrack (amena μ G T i i)) 0 x else 0)
      ((cents m : ℂ)⁻¹ * ∑ j : Site m,
        let k : Site m := Pi.single (0 : Axis) (j 0)
        mode (mon j) (-Pi.single (0 : Axis) u) *
          (beat (PoleTest p R μ) 0 2 ![relay (-k) i, relay k i] / (cents m : ℂ))) := by
  obtain ⟨_, _, _, _, joint⟩ := house.done
  exact hessian_alias (gemF ticket bounds (house.lower m) attached sworn house.amount.1)
    i (joint i i) u

#print axioms hessian_sample
#print axioms grid_windings
#print axioms axial_mode
#print axioms hessian_alias
#print axioms pole_test_alias

/-- The physical determinant has identical diagonal Hessians at opposite
external frequencies. The permutation acts on the two complexified legs. -/
theorem pole_opposite_sample {G : Gauge} {m : Side} {B : Bed} {p : Clip} {R : PathData G}
    {μ τ A Λ ε E : ℝ} (simple : G.Simple) (bounds : R.Bounds p τ A Λ)
    (floor : Floor B p m ε E) (attached : Attached B R) (sworn : Bid.Sworn B m G)
    (hy : 0 < μ) (i : Loc G 1) (k : Site m) :
    beat (PoleTest p R μ) 0 2 ![relay k i, relay (-k) i] =
      beat (PoleTest p R μ) 0 2 ![relay (-k) i, relay k i] := by
  let P := PoleTest p R μ (n:=m)
  have smooth := (pole_peaks p R μ simple bounds hy
    (rank_positive μ bounds floor attached sworn hy |>.isUnit)).1
  let v := ![relay (-k) i, relay k i]
  have swap : v ∘ Equiv.swap (0 : Fin 2) 1 = ![relay k i, relay (-k) i] := by
    funext j
    fin_cases j <;> simp [v]
  have he := note_perm P smooth.analyticAt v (Equiv.swap (0 : Fin 2) 1)
  rw [swap] at he
  rw [beat_as_cost]
  exact congrArg (fun x : ℂ => (Nat.factorial 2 : ℂ) * x) he

/-- The same alphaPay is half the second derivative of the internal Haar
average on the transverse external ray, without a Hessian-volume factor. -/
theorem alpha_stock_derivative {G : Gauge} {F : Award G} {σ K : ℝ}
    (h : ∀ i j, Firm σ K (starTrack (F i j))) (b : G.ColorIndex) :
    alphaPay b (profitable F) = (1/2 : ℝ) * (flareY 2 (fun t : ℝ =>
      stock (F (coord 1,b) (coord 1,b) (axes (t • step (0 : Axis)))))).re := by
  let L := pressLens (profitable F) ![b,b] 1 1
  let p : Track := step (0 : Axis)
  let g := fun t : ℝ => stock (F (coord 1,b) (coord 1,b) (axes (t • p)))
  have hF := h (coord 1,b) (coord 1,b)
  have analytic := priceL (profit F hF.width_pos hF.budget_nonneg h).1 ![b,b] 1 1
  have hx : AnalyticAt ℝ L 0 := analytic
  have ray : (fun t : ℝ => L (0+t • p)) = fun t => (2:ℂ)⁻¹ * g t := by
    funext t; rw [zero_add]; rfl
  have hg : AnalyticAt ℝ g 0 := by
    have hr : AnalyticAt ℝ (fun t : ℝ => L (0+t • p)) 0 :=
      hx.comp_of_eq (by fun_prop) (by simp)
    rw [ray] at hr
    have he : g = fun t => (2:ℂ) * ((2:ℂ)⁻¹ * g t) :=
      funext fun t => by ring
    rw [he]; exact analyticAt_const.mul hr
  change 2 * (speedy L 2 p).re = 1/2 * (flareY 2 g).re
  unfold speedy Tensor.diagonal Tensor.coeff
  rw [_root_.smul_apply, ← sipRay (u:=2) (0:Track) p hx, ray,
    flare_scale (n:=2) hg (2:ℂ)⁻¹]
  simp [Complex.real_smul, Nat.factorial, Complex.mul_re]

#print axioms pole_opposite_sample
#print axioms alpha_stock_derivative

open Filter Matrix Finset Tree Asymptotics Audience Supply
open scoped ContDiff InnerProductSpace ComplexConjugate

/-- Adapted from the October Wilson Yang–Mills source distribution, Apache-2.0
(LICENSE-October.txt), FullPlanned.lean, theorem pouring. This version returns
the common joint symbol and its exact physical Hessians prior to period limits.
The remainder is chosen before the block side and the period sequence. -/
theorem common_bare_hessian_supplier (G : Gauge) (simple : G.Simple)
    (σ ε C Z τ A : ℝ) (hs : 0 < σ) (he : 0 < ε) (hC : 0 ≤ C)
    (hZ : 0 ≤ Z) (hτ : 0 < τ) (hA : 0 ≤ A) :
    ∃ (c D w M E : ℝ) (H : Jar G), 0 < c ∧ 0 ≤ D ∧ 0 < w ∧ H.fees w E ∧ H.grey ∧
      ∀ (m : ℕ → Side),
      Tendsto (fun j => (m j).val) atTop atTop →
      ∀ (B : Bed) (p : Clip) (R : PathData G) (Λ : ℝ), R.Bounds p τ A Λ →
      Attached B R → B.metric.strip σ C → p.direct ≤ Z →
      (∀ n, Floor B p n ε C) → (∀ j, Bid.Sworn B (m j) G) →
      ∃ T : Jar G, T.fees w M ∧ T.soft 3 ∧ ∀ L : Side,
        let F := amena (inch L) G (T.combine H).cast
        ∃ K : ℝ, 0 ≤ K ∧
        (∀ i j, Firm (inch L*c) K (starTrack (F i j))) ∧
        (∀ j, Awards F (PoleTest p R (inch L) (n:=m j))) ∧
        ∀ i, |alphaPay i (profitable F) + G.slopeConstant * Real.log L.val| ≤ D := by
  obtain ⟨k,E,hk,_,H,hH,hL⟩ := vintageWilson G
  obtain ⟨v,M,hv,_,Y⟩ := saunter G simple σ ε C Z τ A hs hC hZ hτ hA
  let w := min k v
  have hw : 0 < w := lt_min hk hv
  have fees : H.fees w E := hH.less hw (min_le_left ..) le_rfl
  obtain ⟨a,b,ha,hb,pole⟩ := astronomy fees hL he hw simple C M
  let d := min σ (min w (1/128))
  have hd : 0 < d := lt_min hs (lt_min hw (by norm_num))
  have hds : d ≤ 1/128 := (min_le_right ..).trans (min_le_right ..)
  obtain ⟨c,hc,_,fine⟩ := physical_fine_strip G d C ε hd hds hC he
  refine ⟨c,cartWeight * costZone a b,w,M,E,H,hc,mul_nonneg cart_weight_pos.le ?_,hw,fees,hL,?_⟩
  · unfold costZone
    positivity
  intro m hm B p R Λ bounds attached metric direct floor sworn
  obtain ⟨T,hT,soft,book⟩ := Y m hm B p R Λ bounds attached metric direct floor sworn
  have paid := hT.less hw (min_le_right ..) le_rfl
  refine ⟨T,paid,soft,?_⟩
  intro L
  let X := (T.combine H).cast
  let y := inch L
  have hy : 0 < y := inch_pos L
  have hy1 : y ≤ 1 := inch_le _
  have combined : (T.combine H).fees w (M+E) := paid.pay fees
  have ticket j : Ticket X (fineFlare p R (m:=m j)) := by
    have actual := (strain p R bounds (m:=m j)).analytic
    have wilson := (Wilson_stream G 2).1 (m j)
    have jet := Jar.sequelQ (actual.sub wilson) wilson (book j) (hL _)
    rw [sub_add_cancel] at jet
    exact Jar.cast_book combined _ jet bounds
  have records j := gemF (ticket j) bounds (floor (m j)) attached (sworn j) hy
  let k' := min σ (min w (y * (1/128)))
  have hk' : 0 < k' := lt_min hs (lt_min hw (by positivity))
  have upper : k' ≤ min w (y * (1/128)) := min_le_right ..
  have play : Play X k' := combined.live.mono (upper.trans (min_le_left ..))
  have strip : B.metric.strip k' C := fun i j => (metric i j).mono (min_le_left ..) le_rfl
  have house : HouseWord G B p C ε k' C y X := ⟨play, strip, ⟨hy,hy1⟩,
    upper.trans (min_le_right ..), hk', massifTabs play hm ticket bounds (floor 1)
      (fun j => floor (m j)) attached sworn strip hy hy1 (upper.trans (min_le_right ..)) hk',
    floor, he⟩
  have yd : y*d ≤ d := mul_le_of_le_one_left hd.le hy1
  have fits : y*d ≤ k' := le_min (yd.trans (min_le_left ..)) (le_min
    (yd.trans ((min_le_right ..).trans (min_le_left ..)))
    (mul_le_mul_of_nonneg_left hds hy.le))
  obtain ⟨K,hK,joint⟩ := fine L B p C k' X house fits
  refine ⟨K,hK,joint,records,?_⟩
  intro i
  obtain ⟨global,shell⟩ := pole (show Orion H w C ε M from ⟨k',y,i,B,p,T,house,paid,soft⟩)
  simpa only [y, inch, inv_inv] using
    (absoluteGeode i joint ha hb hy hy1 global shell)

#print axioms common_bare_hessian_supplier

/-- Retain the strip coefficient on the same physical symbol at each side. -/
theorem common_hessian_supplier_on_strip (G : Gauge) (simple : G.Simple)
    (σ ε C Z τ A : ℝ) (hs : 0 < σ) (he : 0 < ε) (hC : 0 ≤ C)
    (hZ : 0 ≤ Z) (hτ : 0 < τ) (hA : 0 ≤ A) :
    ∃ c D : ℝ, 0 < c ∧ 0 ≤ D ∧ ∀ (L : Side) (m : ℕ → Side),
      Tendsto (fun j => (m j).val) atTop atTop →
      ∀ (B : Bed) (p : Clip) (R : PathData G) (Λ : ℝ), R.Bounds p τ A Λ →
      Attached B R → B.metric.strip σ C → p.direct ≤ Z →
      (∀ n, Floor B p n ε C) → (∀ j, Bid.Sworn B (m j) G) →
      ∃ (F : Award G) (K : ℝ), 0 ≤ K ∧
        (∀ i j, Firm (inch L*c) K (starTrack (F i j))) ∧
        (∀ j, Awards F (PoleTest p R (inch L) (n:=m j))) ∧
        ∀ i, |alphaPay i (profitable F) + G.slopeConstant * Real.log L.val| ≤ D := by
  obtain ⟨c,D,w,M,E,H,hc,hD,_,_,_,rows⟩ := common_bare_hessian_supplier G simple
    σ ε C Z τ A hs he hC hZ hτ hA
  refine ⟨c,D,hc,hD,?_⟩
  intro L m hm B p R Λ bounds attached metric direct floor sworn
  obtain ⟨T,_,_,allSides⟩ := rows m hm B p R Λ bounds attached metric direct floor sworn
  obtain ⟨K,hK,joint,records,logBound⟩ := allSides L
  exact ⟨amena (inch L) G (T.combine H).cast,K,hK,joint,records,logBound⟩

#print axioms common_hessian_supplier_on_strip

/-- Existential-width interface used by the finite-period limit theorems. -/
theorem common_hessian_supplier (G : Gauge) (simple : G.Simple)
    (σ ε C Z τ A : ℝ) (hs : 0 < σ) (he : 0 < ε) (hC : 0 ≤ C)
    (hZ : 0 ≤ Z) (hτ : 0 < τ) (hA : 0 ≤ A) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (L : Side) (m : ℕ → Side),
      Tendsto (fun j => (m j).val) atTop atTop →
      ∀ (B : Bed) (p : Clip) (R : PathData G) (Λ : ℝ), R.Bounds p τ A Λ →
      Attached B R → B.metric.strip σ C → p.direct ≤ Z →
      (∀ n, Floor B p n ε C) → (∀ j, Bid.Sworn B (m j) G) →
      ∃ (F : Award G) (z K : ℝ), 0 < z ∧ 0 ≤ K ∧
        (∀ i j, Firm z K (starTrack (F i j))) ∧
        (∀ j, Awards F (PoleTest p R (inch L) (n:=m j))) ∧
        ∀ i, |alphaPay i (profitable F) + G.slopeConstant * Real.log L.val| ≤ D := by
  obtain ⟨c,D,hc,hD,rows⟩ := common_hessian_supplier_on_strip G simple σ ε C Z τ A hs he hC hZ hτ hA
  refine ⟨D,hD,?_⟩
  intro L m hm B p R Λ bounds attached metric direct floor sworn
  obtain ⟨F,K,hK,joint,records,logBound⟩ := rows L m hm B p R Λ bounds attached metric direct floor sworn
  exact ⟨F,inch L*c,K,mul_pos (inch_pos L) hc,hK,joint,records,logBound⟩

#print axioms common_hessian_supplier
end YM.OctoberShell
