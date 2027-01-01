import SparseRunning.Probe

/-! A right-invariant operator space containing the identity suffices. Read the compressed solution on the identity. This uses no regularity of eigenspaces. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow

namespace SparseRunning

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 600000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable (U : Submodule ℂ (V →L[ℂ] V))

def read (ℓ : V →L[ℂ] ℂ) : V →L[ℂ] (U →L[ℂ] ℂ) := LinearMap.toContinuousLinearMap
  { toFun := fun x => LinearMap.toContinuousLinearMap
      { toFun := fun A => ℓ (A.val x)
        map_add' := fun A B => by
          change ℓ (A.val x + B.val x) = _
          rw [map_add]
        map_smul' := fun c A => by
          change ℓ (c • A.val x) = _
          rw [map_smul]
          rfl }
    map_add' := by
      intro x y
      ext A
      change ℓ (A.val (x+y)) = ℓ (A.val x) + ℓ (A.val y)
      rw [map_add, map_add]
    map_smul' := by
      intro c x
      ext A
      change ℓ (A.val (c • x)) = c • ℓ (A.val x)
      rw [map_smul, map_smul] }

def generator (M : V →L[ℂ] V) (h : ∀ A ∈ U, A * M ∈ U) : U →L[ℂ] U :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => ⟨A.val * M, h _ A.property⟩
      map_add' := fun A B => Subtype.ext (add_mul A.val B.val M)
      map_smul' := fun c A => Subtype.ext (smul_mul_assoc c A.val M) }

def compressed (M : V →L[ℂ] V) (h : ∀ A ∈ U, A * M ∈ U) :
    (U →L[ℂ] ℂ) →L[ℂ] (U →L[ℂ] ℂ) :=
  LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := U →L[ℂ] ℂ) (F' := U →L[ℂ] ℂ)
    { toFun := fun y => y.comp (generator U M h)
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }

theorem eq_motion (M : V →L[ℂ] V) (h : ∀ A ∈ U, A * M ∈ U) (ℓ : V →L[ℂ] ℂ) (x : V) :
    read U ℓ (M x) = compressed U M h (read U ℓ x) := by
  ext
  rfl

theorem rank_dual : Module.finrank ℂ (U →L[ℂ] ℂ) = Module.finrank ℂ U := by
  rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := U) (F' := ℂ)).finrank_eq,
    Module.finrank_linearMap ℂ ℂ]
  simp

end SparseRunning

#print axioms SparseRunning.eq_motion
#print axioms SparseRunning.rank_dual
