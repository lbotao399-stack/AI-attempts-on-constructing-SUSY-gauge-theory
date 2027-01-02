import Su2Joint.Norm
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension

/-! A coefficient functional realizing the norm. Its only use is to estimate a finite exterior integral by the triangle inequality. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable {I : Type} [Fintype I] (s : Size I)

def additive : AddGroupNorm (Bra I) where
  toFun := exterior s
  map_zero' := exterior_zero s
  add_le' := exterior_add s
  neg' p := by simpa only [neg_one_smul,norm_neg,norm_one,one_mul] using exterior_scale s p (-1)
  eq_zero_of_map_eq_zero' p := (exterior_separates s p).mp

theorem supporting (p : Bra I) :
    ∃ φ : Ket I, (∀ q, ‖φ q‖ ≤ exterior s q) ∧ ‖φ p‖ = exterior s p := by
  letI := (additive s).toNormedAddCommGroup
  letI : NormedSpace ℂ (Bra I) := NormedSpace.ofCore {
    norm_nonneg := nonnegative s
    norm_smul := fun z q => exterior_scale s q z
    norm_triangle := exterior_add s
    norm_eq_zero_iff := fun q => exterior_separates s q }
  obtain ⟨φ,hφ,he⟩ := exists_dual_vector'' ℂ p
  refine ⟨φ.toLinearMap,fun q => (φ.le_of_opNorm_le hφ q).trans_eq (one_mul _),?_⟩
  change ‖φ p‖ = ‖p‖
  rw [he]
  change ‖(↑‖p‖ : ℂ)‖ = ‖p‖
  rw [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]

end XuGap.Su2Construction.Joint
end
