import XuGap.LiftFamily

/-!
# Simultaneous short-smear approximation without loss of the original norm
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

open BoundedContinuousFunction
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
variable {ι : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    {m : ℕ} {C : ℝ} (T : ι → LowerTransfer X m C)

def jointTransfer (hc : 0 ≤ C) : LowerTransfer (ι →ᵇ X) m C where
  nonneg := hc
  flow := jointFlow T
  band := jointFlow_band T
  block := jointBlock T
  point := fun j t => (BoundedContinuousFunction.norm_le (by positivity)).mpr fun i => by
    rw [jointBlock_apply]
    exact (T i).point j t
  derivative := jointBlock_deriv T

theorem jointTransfer_part (hc : 0 ≤ C) (i : ι) (f : TimeTest) (j : ℕ) (t : ℝ) :
    (jointTransfer T hc).part f j t i = (T i).part f j t := by
  let Q := evalCLM ℂ (β := X) i
  change Q _ = _
  unfold LowerTransfer.part
  rw [← Q.integral_comp_comm ((jointTransfer T hc).integrable f j t)]
  apply integral_congr_ae
  filter_upwards with s
  rw [map_smul]
  exact congrArg (f s • ·) (jointBlock_apply T j (s+t) i)

theorem jointTransfer_eval (hc : 0 ≤ C) (f : TimeTest) (t : ℝ) (i : ι) :
    (jointTransfer T hc).translate f t i = (T i).translate f t := by
  let Q := evalCLM ℂ (β := X) i
  change Q _ = _
  unfold LowerTransfer.translate
  rw [Q.map_tsum ((jointTransfer T hc).summable f t)]
  exact tsum_congr fun j => jointTransfer_part T hc i f j t

omit [TopologicalSpace ι] [DiscreteTopology ι] in
theorem uniform_short (hc : 0 ≤ C) {r ε : ℝ} (hr : 0 < r) (he : 0 < ε)
    (g : TimeTest) :
    ∃ f, shortSupport r f ∧ ∀ i, ‖(T i).translate g 0 - (T i).translate f 0‖ < ε ∧
      ‖(T i).translate f 0‖ ≤ 2 * liftCost C m g + ε := by
  letI : TopologicalSpace ι := ⊥
  letI : DiscreteTopology ι := discreteTopology_bot ι
  obtain ⟨f,hf,hl,hu⟩ := (jointTransfer T hc).short hr he g
  refine ⟨f,hf,fun i => ?_⟩
  rw [← jointTransfer_eval T hc g 0 i,← jointTransfer_eval T hc f 0 i]
  exact ⟨lt_of_le_of_lt (norm_coe_le_norm
    ((jointTransfer T hc).translate g 0 - (jointTransfer T hc).translate f 0) i) hl,
    (norm_coe_le_norm _ i).trans hu⟩

#print axioms XuGap.jointTransfer_part
#print axioms XuGap.jointTransfer_eval
#print axioms XuGap.uniform_short

end XuGap
