import RegionalLaw.Weighted

/-! Propagate the exponential test in the reverse order of the transition and the absolute norm in forward order. No division by a microscopic Pfaffian. -/
namespace XuGap.RegionalLaw
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 MeasureTheory Filter
open BlockNoise (push Transition)
open WilsonMoment (test test_cont compact_int)
open PhysicalComparison (energy)
open PatchGap (Plaquette)
variable {n m : ℕ} (P : Config n → Config m → ℝ) (law : Transition P)
variable [NeZero n] [NeZero m]
    {I : Finset (Plaquette n)} {O : Finset (Plaquette m)}
    {a b c : ℝ}

def comparison (I : Finset (Plaquette n)) (O : Finset (Plaquette m)) (a b c : ℝ) :=
  ∀ U, (∫ V, P U V * test b O V ∂linkMeasure m) ≤ Real.exp c * test a I U

include law in
theorem positive (h : comparison P I O a b c)
    {f : Config n → ℝ} (hf : Integrable f (linkMeasure n)) (hn : 0 ≤ f) :
    (∫ V, push P f V * test b O V ∂linkMeasure m) ≤
      Real.exp c * ∫ U, f U * test a I U ∂linkMeasure n := by
  rw [weighted P law hf (test_cont b O),← integral_const_mul]
  refine integral_mono (averaged P law hf (test_cont b O))
    ((mul hf (test_cont a I)).const_mul _) (fun U => ?_)
  dsimp only
  rw [mul_left_comm (Real.exp c)]
  exact mul_le_mul_of_nonneg_left (h U) (hn U)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Config n → E) (hf : Integrable f (linkMeasure n))

include law hf in
theorem absolute (h : comparison P I O a b c) :
    (∫ V, ‖push P f V‖ * test b O V ∂linkMeasure m) ≤
      Real.exp c * ∫ U, ‖f U‖ * test a I U ∂linkMeasure n := by
  refine le_trans ?_ (positive P law h hf.norm (fun _ => norm_nonneg _))
  refine integral_mono (mul (BlockNoise.propagate P law f hf).norm (test_cont b O))
    (mul (BlockNoise.propagate P law _ hf.norm) (test_cont b O)) (fun V => ?_)
  exact mul_le_mul_of_nonneg_right (BlockNoise.pointwise P law f V) (Real.exp_pos _).le

end
end XuGap.RegionalLaw
#print axioms XuGap.RegionalLaw.comparison
#print axioms XuGap.RegionalLaw.positive
#print axioms XuGap.RegionalLaw.absolute
