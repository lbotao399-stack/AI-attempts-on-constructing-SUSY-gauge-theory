import WeightedTree.Recover

/-! The original field and the pair of eliminated coordinates and non-tree coordinates are measurably equivalent. The equivalence preserves the original product law. -/
namespace XuGap.WeightedTree
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open B7ActualOldPhysicalConjugation B7ActualOldPhysicalColorGauge
open MeasureTheory
open scoped Matrix
variable {n : ℕ} [NeZero n] (g : Site n → SU2) (U : Config n) (β m : ℝ)
open TreePaths (edges retained haar slice frame readback depend separate)
open ActualU1GaugeContinuityU01 (gaugeDensity_continuous)
variable {l p k : ℕ} [NeZero l] [NeZero p]
    (σ : Site p → Equiv.Perm (Fin 4)) (odd : l = 2*(l/2)+1)
    (F : Config (l*p) → Fin k → Slot (l*p) → ℂ)
    (b : ∀ j i, Measurable (fun A => F A j i))
variable (A : Config (l*p)) (t : edges σ l → SU2) (v : retained (edges σ l) → SU2)
open TreePaths (fill reduced)

include odd in
theorem restore_frame : frame σ (restore σ l (t,v)) = depend σ l t := by
  apply TreePaths.depends
  intro e he
  rw [kept σ odd t v ⟨e,he⟩]
  simp [fill,he]

include odd in
theorem restored : reduced σ (restore σ l (t,v)) = slice (edges σ l) v := by
  rw [reduced,restore_frame σ odd,restore]
  simpa only [inv_inv] using
    PatchGap.gauge_back (slice (edges σ l) v) (depend σ l t)⁻¹

include odd in
theorem pair : arrange σ (restore σ l (t,v)) = (t,v) := by
  refine Prod.ext (funext (kept σ odd t v)) ?_
  funext e
  change reduced σ (restore σ l (t,v)) e.val = v e
  rw [restored σ odd]
  simp [slice,fill,e.property]

theorem restore_measurable (l : ℕ) [NeZero l] : Measurable (restore σ l) := by
  have h : Measurable (fun w : (edges σ l → SU2) × (retained (edges σ l) → SU2) =>
      (depend σ l w.1)⁻¹) := ((TreePaths.depend_measurable σ l).comp measurable_fst).inv
  apply measurable_pi_lambda
  intro e
  exact (((measurable_pi_apply e.1).comp h).mul
    ((measurable_pi_apply e).comp ((TreePaths.slice_measurable _).comp measurable_snd))).mul
      ((measurable_pi_apply (advance e.1 e.2)).comp h).inv

def coordinates (odd : l = 2*(l/2)+1) : Config (l*p) ≃ᵐ
    (edges σ l → SU2) × (retained (edges σ l) → SU2) where
  toFun := arrange σ
  invFun := restore σ l
  left_inv := recover σ odd
  right_inv w := pair σ odd w.1 w.2
  measurable_toFun := (TreePaths.law σ l).measurable
  measurable_invFun := restore_measurable σ l

include odd in
theorem product : MeasurePreserving (coordinates σ odd)
    (linkMeasure (l*p)) ((haar (edges σ l)).prod (haar (retained (edges σ l)))) :=
  TreePaths.law σ l

end
end XuGap.WeightedTree
#print axioms XuGap.WeightedTree.restore_frame
#print axioms XuGap.WeightedTree.restored
#print axioms XuGap.WeightedTree.pair
#print axioms XuGap.WeightedTree.restore_measurable
#print axioms XuGap.WeightedTree.coordinates
#print axioms XuGap.WeightedTree.product
