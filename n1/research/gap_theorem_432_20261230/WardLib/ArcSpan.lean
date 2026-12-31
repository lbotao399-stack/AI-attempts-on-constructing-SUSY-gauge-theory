import WardDag.Terms

noncomputable section

open scoped ContDiff ComplexConjugate InnerProductSpace

open Complex Filter Topology MeasureTheory

/-! In a finite-dimensional space of functions the derivative at a point is a finite combination of values, and the
derivative at the start is bounded by the integrated equation of motion. Used by N7. -/

namespace GoT.ArcSpan

/-- A functional that vanishes where a family of functionals vanishes is a finite combination of the family. -/
theorem comb {X α : Type*} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] (e : α → Module.Dual ℂ X)
    (L : Module.Dual ℂ X) (h : ∀ x, (∀ a, e a x = 0) → L x = 0) : ∃ c : α →₀ ℂ, ∀ x, L x = c.sum fun a z => z * e a x := by
  have : L ∈ Submodule.span ℂ (Set.range e) := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℂ (Set.range e)), Submodule.mem_dualAnnihilator]
    intro x hx
    rw [Submodule.mem_dualCoannihilator] at hx
    exact h x fun a => hx _ (Submodule.subset_span ⟨a, rfl⟩)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp this
  refine ⟨c, fun x => ?_⟩
  rw [← hc]
  simp [Finsupp.sum, LinearMap.sum_apply]

/-- the differentiable functions -/
def Dif : Submodule ℂ (ℝ → ℂ) where
  carrier := {f | Differentiable ℝ f}
  zero_mem' := differentiable_const 0
  add_mem' hf hg := Differentiable.add hf hg
  smul_mem' c _ hf := Differentiable.const_smul hf c

variable {X Y : Submodule ℂ (ℝ → ℂ)}

theorem deriv_comb [FiniteDimensional ℂ X] (hX : X ≤ Dif) :
    ∃ c : ℝ →₀ ℂ, ∀ G ∈ X, deriv G 0 = c.sum fun t z => z * G t := by
  let L : Module.Dual ℂ X :=
    { toFun := fun G => deriv G.1 0
      map_add' := fun f g => deriv_add (hX f.2 0) (hX g.2 0)
      map_smul' := fun c f => deriv_const_smul c (hX f.2 0) }
  obtain ⟨c, hc⟩ := comb (fun t : ℝ => (LinearMap.proj t : (ℝ → ℂ) →ₗ[ℂ] ℂ) ∘ₗ X.subtype) L fun G h => by
    have : G.1 = 0 := funext h
    change deriv G.1 0 = 0
    rw [this]; exact deriv_const 0 0
  exact ⟨c, fun G hG => hc ⟨G, hG⟩⟩

/-- If `G` obeys `G' = F` in integrated form up to `b` on `[0, 1]`, then `G'(0) = F(0)` up to `C b`. -/
theorem deriv_bound [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y] (hX : X ≤ Dif) (hY : Y ≤ Dif) :
    ∃ C : ℝ, ∀ G ∈ X, ∀ F ∈ Y, ∀ b : ℝ, (∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖G τ - G 0 - ∫ t in (0 : ℝ)..τ, F t‖ ≤ b) →
      ‖deriv G 0 - F 0‖ ≤ C * b := by
  have int (F : Y) (τ : ℝ) : IntervalIntegrable F.1 volume 0 τ := (hY F.2).continuous.intervalIntegrable _ _
  let L : Module.Dual ℂ (X × Y) :=
    { toFun := fun p => deriv p.1.1 0 - p.2.1 0
      map_add' := fun f g => by
        have := deriv_add (hX f.1.2 0) (hX g.1.2 0)
        change deriv (f.1.1 + g.1.1) 0 - (f.2.1 0 + g.2.1 0) = _
        have e : deriv (f.1.1 + g.1.1) 0 = deriv f.1.1 0 + deriv g.1.1 0 := this
        rw [e]; ring
      map_smul' := fun c f => by
        have e : deriv (c • f.1.1) 0 = c • deriv f.1.1 0 := deriv_const_smul c (hX f.1.2 0)
        change deriv (c • f.1.1) 0 - c * f.2.1 0 = c * (deriv f.1.1 0 - f.2.1 0)
        rw [e, smul_eq_mul]; ring }
  let E (τ : Set.Icc (0 : ℝ) 1) : Module.Dual ℂ (X × Y) :=
    { toFun := fun p => p.1.1 τ - p.1.1 0 - ∫ t in (0 : ℝ)..τ, p.2.1 t
      map_add' := fun f g => by
        change (f.1.1 τ + g.1.1 τ) - (f.1.1 0 + g.1.1 0) - ∫ t in (0 : ℝ)..τ, (f.2.1 t + g.2.1 t) = _
        rw [intervalIntegral.integral_add (int _ _) (int _ _)]; ring
      map_smul' := fun c f => by
        change c * f.1.1 τ - c * f.1.1 0 - ∫ t in (0 : ℝ)..τ, c * f.2.1 t = c * _
        rw [intervalIntegral.integral_const_mul]; ring }
  obtain ⟨c, hc⟩ := comb E L fun p h => by
    have hG : HasDerivWithinAt p.1.1 (deriv p.1.1 0) (Set.Icc 0 1) 0 := (hX p.1.2 0).hasDerivAt.hasDerivWithinAt
    have hF : HasDerivWithinAt (fun τ => p.1.1 0 + ∫ t in (0 : ℝ)..τ, p.2.1 t) (p.2.1 0) (Set.Icc 0 1) 0 := by
      have := intervalIntegral.integral_hasDerivAt_right (int p.2 0)
        ((hY p.2.2).continuous.stronglyMeasurableAtFilter _ _) (hY p.2.2).continuous.continuousAt
      exact (this.const_add _).hasDerivWithinAt
    have eq : ∀ τ ∈ Set.Icc (0 : ℝ) 1, p.1.1 τ = p.1.1 0 + ∫ t in (0 : ℝ)..τ, p.2.1 t := fun τ hτ => by
      have : p.1.1 τ - p.1.1 0 - ∫ t in (0 : ℝ)..τ, p.2.1 t = 0 := h ⟨τ, hτ⟩
      linear_combination this
    have u : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) 0 := uniqueDiffOn_Icc zero_lt_one 0 (by simp)
    have := u.eq_deriv _ hG (hF.congr eq (eq 0 (by simp)))
    change deriv p.1.1 0 - p.2.1 0 = 0
    rw [this, sub_self]
  refine ⟨∑ t ∈ c.support, ‖c t‖, fun G hG F hF b hb => ?_⟩
  have := hc (⟨G, hG⟩, ⟨F, hF⟩)
  change deriv G 0 - F 0 = _ at this
  rw [this, Finsupp.sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hb t.1 t.2) (norm_nonneg _)

/-- polynomials along a great circle are differentiable -/
theorem poly_dif (p : MvPolynomial (Fin 4) ℂ) (w η : E4) :
    (fun t : ℝ => p.eval fun μ => (arc w η t μ : ℂ)) ∈ Dif := by
  have v (μ) : Differentiable ℝ fun t : ℝ => (arc w η t μ : ℂ) := by
    simp only [arc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact Complex.ofRealCLM.differentiable.comp
      ((Real.differentiable_cos.mul_const _).add (Real.differentiable_sin.mul_const _))
  change Differentiable ℝ _
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (v i)

end GoT.ArcSpan
