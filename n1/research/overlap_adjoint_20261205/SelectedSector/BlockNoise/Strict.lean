import BlockNoise.Contract

/-! After a block, a nonnegative incoming density of strictly positive mass is strictly positive at every output. The input density may vanish on positive-measure sets. -/
namespace XuGap.BlockNoise
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
open ActualRepairReferenceMeasurable851 MeasureTheory
variable {n m : ℕ} (P : Config n → Config m → ℝ)

variable (t : Transition P) (f : Config n → ℝ) (hf : Integrable f (linkMeasure n))
    (hn : 0 ≤ f) (hp : 0 < ∫ U, f U ∂linkMeasure n)

include t hn in
theorem preserves_order (V : Config m) : 0 ≤ push P f V :=
  integral_nonneg fun U => mul_nonneg (t.pos U V).le (hn U)

include t hf hn hp in
theorem strict (V : Config m) : 0 < push P f V := by
  refine lt_of_le_of_ne (preserves_order P t f hn V) ?_
  intro a
  have e := (integral_eq_zero_iff_of_nonneg
    (fun U => show 0 ≤ P U V • f U from mul_nonneg (t.pos _ _).le (hn U))
    (incoming P t f hf V)).mp a.symm
  apply hp.ne'
  apply integral_eq_zero_of_ae
  filter_upwards [e] with U h
  exact (mul_eq_zero.mp h).resolve_left (t.pos _ _).ne'

include t hf hn in
theorem sandwich (b c : ℝ) (lo : ∀ U V, b ≤ P U V) (hi : ∀ U V, P U V ≤ c)
    (V : Config m) :
    b * (∫ U, f U ∂linkMeasure n) ≤ push P f V ∧
    push P f V ≤ c * ∫ U, f U ∂linkMeasure n := by
  rw [← integral_const_mul,← integral_const_mul]
  exact ⟨integral_mono (hf.const_mul b) (incoming P t f hf V)
      (fun U => mul_le_mul_of_nonneg_right (lo U V) (hn U)),
    integral_mono (incoming P t f hf V) (hf.const_mul c)
      (fun U => mul_le_mul_of_nonneg_right (hi U V) (hn U))⟩

end
end XuGap.BlockNoise
#print axioms XuGap.BlockNoise.preserves_order
#print axioms XuGap.BlockNoise.strict
#print axioms XuGap.BlockNoise.sandwich
