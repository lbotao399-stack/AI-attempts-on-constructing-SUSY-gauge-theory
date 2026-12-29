import HistoryColumns

/-!
# The probability of a terminal patch under one original normalized intermediate link kernel
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped BigOperators
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 (Config linkMeasure)
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000
variable {n m : ℕ}
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance

structure PatchTest (n : ℕ) where
  f : Config n → ℝ
  meas : Measurable f
  bound : ∀ U, f U ∈ Set.Icc (0:ℝ) 1

def PatchTest.onSet (P : Set (Config n)) (e : MeasurableSet P) : PatchTest n where
  f := P.indicator (fun _ => 1)
  meas := measurable_const.indicator e
  bound U := by
    by_cases u : U ∈ P <;> simp [Set.indicator,u]

theorem PatchTest.norm_le (z : PatchTest n) (U : Config n) : ‖z.f U‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (z.bound _).1]
  exact (z.bound _).2

theorem PatchTest.integrable (z : PatchTest n) {g : Config n → ℝ}
    (e : Integrable g (linkMeasure n)) : Integrable (fun U => z.f U * g U) (linkMeasure n) :=
  e.bdd_mul' z.meas.aestronglyMeasurable (Eventually.of_forall z.norm_le)

def Bond.back (w : Bond n m) (z : PatchTest m) : PatchTest n where
  f U := ∫ V, z.f V * w.read U V ∂linkMeasure m
  meas := ((z.meas.comp measurable_snd).mul w.meas).stronglyMeasurable.integral_prod_right'.measurable
  bound U := by
    refine ⟨integral_nonneg (fun V => mul_nonneg (z.bound V).1 (w.pos U V)),?_⟩
    exact (integral_mono (z.integrable (bond_integrable w U)) (bond_integrable w U)
      (fun V => mul_le_of_le_one_left (w.pos U V) (z.bound V).2)).trans_eq (w.unit U)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.PatchTest.norm_le
#print axioms XuGap.MagneticGrid.PatchTest.integrable
