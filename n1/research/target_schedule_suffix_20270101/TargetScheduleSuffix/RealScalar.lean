import TargetScheduleSuffix.Reading

/-! The real restriction of the additive vacuum normalization follows by local reality on admissible inputs. The state spaces need no global conjugate-linear identities. -/

namespace TargetScheduleSuffix
open Paper.Step13TraceCore Paper.Step13ScalarAssembly Paper.Step13DependentLocalReturn
open Paper.Step13DependentLocalFit Paper.Step14DependentHolomorphicFit
open Set Filter
open scoped Topology
noncomputable section
attribute [local instance] History.ng History.space History.conj
variable {n : ℕ} (A : History n)

structure RealSteps : Prop where
  init : ∀ z ∈ cell A (Fin.last n), z.im = 0 → (A.R.startupScalar z).im = 0
  each : ∀ (j : Fin n) (z : ℂ) (a : A.R.State j.succ),
    z ∈ cell A j.succ → a ∈ A.localStep.room j.succ → z.im = 0 → star a = a →
    (A.R.step j z a).2.1.im = 0

theorem state_real {t : ℝ} (h : domain A t) (s : Fin (n+1)) :
    star (arrays A.R (fit A t) s) = arrays A.R (fit A t) s := by
  have k := (fitted A h).1
  have e (i) : star (fit A t i) = fit A t i := Complex.conj_eq_iff_im.mpr (real_fit A h i)
  induction s using Fin.reverseInduction with
  | last =>
    rw [arrays_last,← A.localStep.startReal _ (inside_cell A k _),e]
  | cast j ih =>
    rw [arrays_step,← A.localStep.stepReal j _ _ (inside_cell A k _) (in_room A k _),e,ih]

theorem extracted_real (r : RealSteps A) {t : ℝ} (h : domain A t) (s : Fin (n+1)) :
    (extracted A.R (fit A t) s).im = 0 := by
  have k := (fitted A h).1
  induction s using Fin.reverseInduction with
  | last =>
    rw [extracted_last]
    exact r.init _ (inside_cell A k _) (real_fit A h _)
  | cast j ih =>
    rw [extracted_step,Complex.add_im,ih,zero_add]
    exact r.each j _ _ (inside_cell A k _) (in_room A k _) (real_fit A h _) (state_real A h _)

theorem scalar_real (r : RealSteps A) {t : ℝ} (h : domain A t) :
    (scalarCurve A t).im = 0 := extracted_real A r h 0

end
end TargetScheduleSuffix

#print axioms TargetScheduleSuffix.RealSteps
#print axioms TargetScheduleSuffix.state_real
#print axioms TargetScheduleSuffix.extracted_real
#print axioms TargetScheduleSuffix.scalar_real
