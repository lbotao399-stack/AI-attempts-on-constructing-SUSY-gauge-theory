import TargetReconstruction.ChargeAlgebra.Nodes

namespace TargetReconstruction.ChargeAlgebra
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

section Weights
variable {m : ℕ → ℕ} {w : ℕ → ℕ → ℝ} (hw : ∀ R r, 0 ≤ w R r)
  (hs : ∀ R, ∑ r ∈ Finset.range (m R), w R r = 1)
  (ht : ∀ r, Tendsto (fun R => w R r) atTop (𝓝 0))

include hw hs ht

/-- An eventual upper bound holds for the averages with any positive slack. -/
theorem average_lt (f : ℕ → ℝ) {c d : ℝ} (hcd : c < d)
    (hf : ∀ᶠ r in atTop, f r ≤ c) :
    ∀ᶠ R in atTop, ∑ r ∈ Finset.range (m R), w R r * f r < d := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hf
  let u (R r : ℕ) := w R r * max (f r - c) 0
  have hu : Tendsto (fun R => ∑ r ∈ Finset.range N, u R r) atTop (𝓝 0) := by
    simpa [u] using tendsto_finsetSum (Finset.range N)
      (fun r _ => (ht r).mul_const (max (f r - c) 0))
  filter_upwards [hu.eventually_lt_const (sub_pos.mpr hcd)] with R hR
  rw [← sub_lt_sub_iff_right c]
  conv_lhs => rhs; rw [← one_mul c, ← hs R, Finset.sum_mul]
  rw [← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt ?_ hR
  calc
    _ ≤ ∑ r ∈ Finset.range (m R), if r < N then u R r else 0 := by
      apply Finset.sum_le_sum
      intro r _
      rw [← mul_sub]
      split
      · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hw R r)
      · exact mul_nonpos_of_nonneg_of_nonpos (hw R r) (sub_nonpos.mpr (hN r (by omega)))
    _ ≤ _ := by
      rw [← Finset.sum_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact fun r hr => Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
      · exact fun r _ _ => mul_nonneg (hw R r) (le_max_right _ _)

/-- Averages with vanishing individual weights preserve complex limits. -/
theorem average_limit {f : ℕ → ℂ} {z : ℂ} (hf : Tendsto f atTop (𝓝 z)) :
    Tendsto (fun R => ∑ r ∈ Finset.range (m R), (w R r : ℂ) * f r) atTop (𝓝 z) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h := average_lt hw hs ht (fun r => ‖f r - z‖) (half_lt_self hε)
    ((Metric.tendsto_nhds.mp hf _ (half_pos hε)).mono fun r hr => by
      simpa only [dist_eq_norm] using hr.le)
  filter_upwards [h] with R hR
  have hz : ∑ r ∈ Finset.range (m R), (w R r : ℂ) * z = z := by
    rw [← Finset.sum_mul, ← ofReal_sum, hs, ofReal_one, one_mul]
  rw [dist_eq_norm]
  conv_lhs => arg 1; rhs; rw [← hz]
  rw [← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt ((norm_sum_le _ _).trans ?_) hR
  apply Finset.sum_le_sum
  intro r _
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw R r)]
end Weights

/-- Each test function in a ball average is real valued. -/
theorem real_average {h : ℕ → Test} (hh : IsBallAverage h) (R : ℕ) (x : Space) :
    h R x = conj (h R x) := by
  obtain ⟨h₀, ⟨t,b,_,_,_,_,hb⟩, m,w,_,_,_,he⟩ := hh
  simp [he, sum_apply, hb]

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H} {J : Fin 2 → V} {X : V} {Y : Fin 2 → Fin 2 → V}
  {e : ℂ} (W : Wightman o T) (D : ChargeData o T Q Qstar J X Y e)

include W

/-- A smeared field matrix element acts linearly on test functions. -/
def element (W : Wightman o T) (v : V) (ψ χ : T.domain) : Test →ₗ[ℂ] ℂ where
  toFun f := ⟪(ψ:T.H), T.field v f χ⟫_ℂ
  map_add' f g := by
    have ha := W.linear v 1 f g χ
    simp only [one_smul] at ha
    rw [ha, Submodule.coe_add, inner_add_right]
  map_smul' z f := by
    have hz := W.linear v 1 0 0 χ
    simp only [one_smul, add_zero] at hz
    have h0 : T.field v 0 χ = 0 := by
      exact (add_left_cancel (show T.field v 0 χ + T.field v 0 χ = T.field v 0 χ + 0
        from hz.symm.trans (add_zero _).symm))
    have ha := W.linear v z f 0 χ
    simp only [h0, add_zero] at ha
    rw [ha, Submodule.coe_smul_of_tower, inner_smul_right]
    rfl

include D

/-- The current converges weakly to the charge along every ball average. -/
theorem current_limit (α : Fin 2) {h : ℕ → Test} (hh : IsBallAverage h) (ψ χ : T.domain) :
    Tendsto (fun R => ⟪(ψ:T.H), T.field (J α) (h R) χ⟫_ℂ) atTop (𝓝 ⟪(ψ:T.H), Q α χ⟫_ℂ) := by
  obtain ⟨h₀,hseq,m,w,hw,hs,ht,he⟩ := hh
  change Tendsto (fun R => element W (J α) ψ χ (h R)) _ _
  simp only [he, map_sum, map_smul, smul_eq_mul]
  exact average_limit hw hs ht (D.charge α h₀ hseq ψ χ)

/-- The current in the first slot also converges weakly to the charge. -/
theorem current_left (α : Fin 2) {h : ℕ → Test} (hh : IsBallAverage h) (ψ χ : T.domain) :
    Tendsto (fun R => ⟪(T.field (J α) (h R) ψ : T.H), χ⟫_ℂ) atTop (𝓝 ⟪Q α ψ, (χ:T.H)⟫_ℂ) := by
  simpa only [← starRingEnd_apply, inner_conj_symm] using (current_limit W D α hh χ ψ).star

end
end TargetReconstruction.ChargeAlgebra

