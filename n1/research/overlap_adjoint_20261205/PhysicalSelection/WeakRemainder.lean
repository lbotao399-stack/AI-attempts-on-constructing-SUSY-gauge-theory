import PhysicalSelection.WeakBound

/-! Recover every fixed reading from the separated ones. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 2000000

variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (w : I → H) (total : Dense (↑(Submodule.span ℂ (range w)) : Set H))
    (x : ℝ → H)
    (small : ∀ i, Tendsto (fun t => ⟪w i,x t⟫_ℂ) atTop (𝓝 0))

include small in
theorem span_small (z : H) (h : z ∈ Submodule.span ℂ (range w)) :
    Tendsto (fun t => ⟪z,x t⟫_ℂ) atTop (𝓝 0) := by
  induction h using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i,rfl⟩ := hu
    exact small i
  | zero => simp
  | add a b _ _ ha hb => simpa only [inner_add_left,add_zero] using ha.add hb
  | smul c a _ ha => simpa only [inner_smul_left,mul_zero] using ha.const_mul (conj c)

include total small in
theorem weak_remainder (R : Submodule ℂ H) [FiniteDimensional ℂ R] (C : ℝ)
    (bound : ∀ᶠ t in atTop, ∃ v : R, ‖x t - (v:H)‖ ≤ C)
    (u : H) : Tendsto (fun t => ⟪u,x t⟫_ℂ) atTop (𝓝 0) := by
  obtain ⟨B,hB,hb⟩ := bounded_residual w total x small R C bound
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨z,hz,hd⟩ := Metric.mem_closure_iff.mp (total u) (ε/2/B)
    (div_pos (half_pos he) hB)
  have hl := (Metric.tendsto_nhds.mp (span_small w x small z hz)) _ (half_pos he)
  filter_upwards [hl,hb] with t ht hn
  rw [dist_zero_right] at ht ⊢
  have h : ‖⟪u-z,x t⟫_ℂ‖ < ε/2 := by
    rw [dist_eq_norm,lt_div_iff₀ hB] at hd
    exact ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hn (norm_nonneg _))).trans_lt hd
  rw [show u = u-z+z by exact (sub_add_cancel u z).symm,inner_add_left]
  exact (norm_add_le _ _).trans_lt ((add_lt_add h ht).trans_eq (add_halves ε))

#print axioms XuGap.NativeSchwartz.span_small
#print axioms XuGap.NativeSchwartz.weak_remainder
end XuGap.NativeSchwartz
