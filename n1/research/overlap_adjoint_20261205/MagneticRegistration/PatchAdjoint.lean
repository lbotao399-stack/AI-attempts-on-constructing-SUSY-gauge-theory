import PatchPullback

/-!
# Exact adjoint identity before restricting a signed source to a terminal patch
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

def PatchTest.read (z : PatchTest n) (g : Config n → ℝ) :=
  ∫ U, z.f U * g U ∂linkMeasure n

theorem PatchTest.set_read (P : Set (Config n)) (e : MeasurableSet P)
    (g : Config n → ℝ) :
    (onSet P e).read g = ∫ U in P, g U ∂linkMeasure n := by
  rw [←integral_indicator e]
  unfold read
  refine integral_congr_ae (Eventually.of_forall ?_)
  intro U
  by_cases h : U ∈ P <;> simp [onSet,Set.indicator,h]

theorem PatchTest.cap (z : PatchTest n) {g : Config n → ℝ}
    (e : Integrable g (linkMeasure n)) (q : ∀ U, 0 ≤ g U) :
    z.read g ≤ ∫ U, g U ∂linkMeasure n :=
  integral_mono (z.integrable e) e (fun U => mul_le_of_le_one_left (q U) (z.bound U).2)

theorem Bond.adjoint (w : Bond n m) (z : PatchTest m) {g : Config n → ℝ}
    (p : Measurable g) (e : Integrable g (linkMeasure n)) :
    (w.back z).read g = z.read (w.out g) := by
  have h : Integrable (Function.uncurry (fun U V => z.f V * (g U * w.read U V)))
      ((linkMeasure n).prod (linkMeasure m)) :=
    (joint_integrable w p e).bdd_mul' (z.meas.comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall (fun x => z.norm_le x.2))
  unfold PatchTest.read Bond.back Bond.out
  dsimp only
  simp_rw [←integral_mul_const,←integral_const_mul]
  rw [← integral_integral_swap h]
  congr 1
  ext U
  congr 1
  ext V
  ring

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.PatchTest.set_read
#print axioms XuGap.MagneticGrid.PatchTest.cap
#print axioms XuGap.MagneticGrid.Bond.adjoint
