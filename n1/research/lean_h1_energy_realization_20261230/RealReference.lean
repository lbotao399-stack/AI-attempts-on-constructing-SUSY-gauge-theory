import EnergyClaim

/-!
# Reference measure of the time translation representation
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.Realization

def ref (e : ℝ) : Measure ℝ := Measure.dirac 0 + volume.restrict (Ioi e)

theorem sigma_finite (e : ℝ) : SigmaFinite (ref e) := by unfold ref; infer_instance

theorem ref_null (e : ℝ) {s : Set ℝ} (m : MeasurableSet s) :
    ref e s = 0 ↔ 0 ∉ s ∧ volume (s ∩ Ioi e) = 0 := by
  rw [ref,Measure.add_apply,Measure.dirac_apply' _ m,Measure.restrict_apply m]
  by_cases h : (0 : ℝ) ∈ s <;> simp [h]

theorem dominated (e : ℝ) (ν : Measure ℝ)
    (a : ∀ s : Set ℝ, MeasurableSet s → 0 ∉ s → volume (s ∩ Ioi e) = 0 → ν s = 0) :
    ν ≪ ref e := by
  refine Measure.AbsolutelyContinuous.mk fun s ms h => ?_
  exact a s ms ((ref_null e ms).mp h).1 ((ref_null e ms).mp h).2

#print axioms GoT.Realization.ref
#print axioms GoT.Realization.sigma_finite
#print axioms GoT.Realization.ref_null
#print axioms GoT.Realization.dominated
end GoT.Realization
