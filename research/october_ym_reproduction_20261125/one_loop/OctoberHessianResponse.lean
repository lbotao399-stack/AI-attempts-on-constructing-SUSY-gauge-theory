import OctoberHessianLimit

set_option autoImplicit false
noncomputable section
namespace YM.OctoberShell
open Function Filter Lattice RG Wilson Exterior Precision Bloch Laurent Stationary
open scoped Topology BigOperators

/-- The mixed volume-normalized determinant Hessian converges at any real
external momentum, along any converging choice of lifted grid frequencies. -/
theorem mixed_hessian_response {G : Gauge} {σ K : ℝ} {F : Award G}
    {m : ℕ → Side} (hm : Tendsto (fun t => (m t).val) atTop atTop)
    {P : (t : ℕ) → Link G (m t) → ℝ} (records : ∀ t, Awards F (P t))
    (i j : Loc G 1) (joint : Firm σ K (starTrack (F i j)))
    (k : (t : ℕ) → Site (m t)) (u : ℕ → Momentum) {p : Momentum}
    (lifts : ∀ t, rolls (mon (k t)) (u t)) (moves : Tendsto u atTop (𝓝 p))
    (real_p : star p = p) :
    Tendsto (fun t => beat (P t) 0 2 ![relay (-(k t)) i, relay (k t) j] /
      (cents (m t) : ℂ)) atTop (𝓝 (stock (F i j p))) := by
  have pos := joint.width_pos
  have avg := fireworks (F i j) joint (b:=σ/2) (by positivity) (by linarith)
  have value : Tendsto (fun t => stock (F i j (mon (k t)))) atTop (𝓝 (stock (F i j p))) := by
    apply ((avg.analytic (avg.in_range real_p)).continuousAt.tendsto.comp moves).congr
    intro t
    exact ((lifts t).apply avg (avg.in_range (real_frequency (k t)))).symm
  have err : Tendsto (fun t => shop (m t) (F i j (mon (k t))) -
      stock (F i j (mon (k t)))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun t =>
      (stock_take (F i j) joint (Work.F07.realStrip _ pos (real_frequency (k t)))).tryout (m t))
      (mesh_tend m hm (by linarith : 0 < σ/4))
  have total := err.add value
  simp only [sub_add_cancel, zero_add] at total
  apply total.congr
  intro t
  rw [(records t) i j, if_pos (neg_add_cancel _),
    mul_div_cancel_left₀ _ (by exact_mod_cast (cents_pos (m:=m t)).ne')]

/-- A cofinal family fixes every externally evaluated, internally averaged
matrix element, regardless of the joint symbols' strips and bounds. -/
theorem averaged_hessian_unique {G : Gauge} {σ K τ A : ℝ} {F H : Award G}
    {m : ℕ → Side} (hm : Tendsto (fun t => (m t).val) atTop atTop)
    {P : (t : ℕ) → Link G (m t) → ℝ} (fP : ∀ t, Awards F (P t))
    (hP : ∀ t, Awards H (P t)) (i j : Loc G 1)
    (f : Firm σ K (starTrack (F i j))) (h : Firm τ A (starTrack (H i j)))
    {p : Momentum} (real_p : star p = p) : stock (F i j p) = stock (H i j p) := by
  obtain ⟨k,u,moves,lifts⟩ := mesh_stride m hm p real_p
  exact tendsto_nhds_unique (mixed_hessian_response hm fP i j f k u lifts moves real_p)
    (mixed_hessian_response hm hP i j h k u lifts moves real_p)

/-- The October supplier fixes the averaged response even for competing
analytic records supported on disjoint cofinal families of admitted sides. -/
theorem physical_response_unique (G : Gauge) (simple : G.Simple)
    (σ ε C Z τ A : ℝ) (hs : 0 < σ) (he : 0 < ε) (hC : 0 ≤ C)
    (hZ : 0 ≤ Z) (hτ : 0 < τ) (hA : 0 ≤ A) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (L : Side) (B : Bed) (p : Clip) (R : PathData G) (Λ : ℝ),
      R.Bounds p τ A Λ → Attached B R → B.metric.strip σ C → p.direct ≤ Z →
      (∀ n, Floor B p n ε C) → ∀ (s : ℕ → Side),
      Tendsto (fun t => (s t).val) atTop atTop → (∀ t, Bid.Sworn B (s t) G) →
      ∃ F : Award G, (∀ n, Bid.Sworn B n G → Awards F (PoleTest p R (inch L) (n:=n))) ∧
        (∀ b, |alphaPay b (profitable F) + G.slopeConstant * Real.log L.val| ≤ D) ∧
        ∀ (m : ℕ → Side), Tendsto (fun t => (m t).val) atTop atTop →
        (∀ t, Bid.Sworn B (m t) G) → ∀ (H : Award G),
        (∀ t, Awards H (PoleTest p R (inch L) (n:=m t))) →
        ∀ (i j : Loc G 1) (z K : ℝ), Firm z K (starTrack (H i j)) →
        ∀ x : Momentum, star x = x → stock (H i j x) = stock (F i j x) := by
  obtain ⟨D,hD,rows⟩ := cofinal_hessian_limit G simple σ ε C Z τ A hs he hC hZ hτ hA
  refine ⟨D,hD,?_⟩
  intro L B p R Λ bounds attached metric clip floor s grows sworn
  obtain ⟨F,_,_,_,_,joint,records,logBound,_⟩ :=
    rows L B p R Λ bounds attached metric clip floor s grows sworn
  refine ⟨F,records,logBound,?_⟩
  intro m hm ok H hH i j z K regular x real_x
  exact averaged_hessian_unique hm hH (fun t => records (m t) (ok t)) i j regular (joint i j) real_x

/-- Internal odd characters have exactly zero grid average at every side. -/
theorem invisible_internal_difference (m : Side) (r : Cover) :
    shop m (fun q => mode q r - mode q (-r)) = 0 := by
  change shop m ((fun q => mode q r) - (fun q => mode q (-r))) = 0
  rw [shop_sub, mode_on, mode_on]
  simp only [map_neg, neg_eq_zero, sub_self]

theorem invisible_difference_value :
    let q : Momentum := Pi.single (0 : Axis) ((Real.pi : ℂ)/2)
    mode q (step (0 : Axis)) - mode q (-(step (0 : Axis))) = 2 * Complex.I := by
  intro q
  rw [mode_opposite, Exterior.factor, show q 0 = (Real.pi : ℂ)/2 by simp [q],
    mul_comm Complex.I, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  ring

#print axioms mixed_hessian_response
#print axioms averaged_hessian_unique
#print axioms physical_response_unique
#print axioms invisible_internal_difference
#print axioms invisible_difference_value
end YM.OctoberShell
