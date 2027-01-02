import Su2Joint.Naturality

/-! Arbitrary ordered left derivatives followed by setting all tags to zero commute with the conditional map on every exterior polynomial. -/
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

open CliffordAlgebra
variable {I J : Type}

def coefficient (I : Type) : List J → Bra (I ⊕ J) →ₗ[ℂ] Bra I
  | [] => (ExteriorAlgebra.map (spin I J)).toLinearMap
  | j::L => (coefficient I L).comp (contractLeft (LinearMap.proj (Sum.inr j)))

theorem coefficient_step (j : J) (L : List J) (p : Bra (I ⊕ J)) :
    coefficient I (j::L) p = coefficient I L
      (contractLeft (LinearMap.proj (Sum.inr j)) p) := rfl

variable (U : Config (n*3))

theorem tagged_pure (p : Bra (Slot (n*3))) :
    tagged U J (ExteriorAlgebra.map (physicalRows _ _) p) =
      ExteriorAlgebra.map (physicalRows _ _) (conditional U p) := by
  rw [tagged,conditional,gaussian_precompose,gaussian_natural]
  congr 2

theorem tagged_nil (p : Bra (Slot (n*3) ⊕ J)) :
    coefficient (Slot n) [] (tagged U J p) =
      conditional U (coefficient (Slot (n*3)) [] p) := by
  simp only [coefficient,AlgHom.toLinearMap_apply,tagged,conditional,gaussian_precompose,
    gaussian_natural]
  rfl

theorem tagged_delete (j : J) (p : Bra (Slot (n*3) ⊕ J)) :
    contractLeft (LinearMap.proj (Sum.inr j)) (tagged U J p) =
      tagged U J (contractLeft (LinearMap.proj (Sum.inr j)) p) := by
  rw [tagged,gaussian_delete]
  rfl

theorem tagged_coefficient (L : List J) (p : Bra (Slot (n*3) ⊕ J)) :
    coefficient (Slot n) L (tagged U J p) =
      conditional U (coefficient (Slot (n*3)) L p) := by
  induction L generalizing p with
  | nil => exact tagged_nil _ _
  | cons j L ih => rw [coefficient_step,tagged_delete,ih,coefficient_step]

end XuGap.Su2Construction.Joint
end
