import XuGap.SaturatedWord
import XuGap.EquationUnits
import XuGap.PartitionPositive

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# The modes are the kernel of the actual massless overlap
-/

variable {n : ℕ}

def unsort (n : ℕ) (z : Row (slotCount n)) : Slot n → ℂ := fun i => z (slotOrder n i)

theorem unsort_orderRow (u : Slot n → ℂ) : unsort n (orderRow u) = u := by
  funext i
  simp [unsort,orderRow]

theorem orderRow_unsort (z : Row (slotCount n)) : orderRow (unsort n z) = z := by
  funext i
  simp [unsort,orderRow]

theorem order_zero (u : Slot n → ℂ) : orderRow u = 0 ↔ u = 0 := by
  constructor
  · intro h
    rw [← unsort_orderRow u,h]
    rfl
  · rintro rfl
    rfl

theorem transpose_kernel (M : Op n) (h : Skew (orderedMatrix M)) (u : Slot n → ℂ) :
    orderRow u ᵥ* orderedMatrix M = 0 ↔ M *ᵥ u = 0 := by
  have ht : Mᵀ = -M := by
    ext i j
    simpa only [orderedMatrix,Equiv.symm_apply_apply] using h (slotOrder n i) (slotOrder n j)
  rw [← ordered_vec,order_zero,← Matrix.mulVec_transpose,ht,Matrix.neg_mulVec,neg_eq_zero]

variable (r : XuGap.ActualU1FiniteRegulator) (U : r.gaugeConfig)

def actualForm : Kernel (slotCount r.geometry.n) :=
  orderedMatrix (majoranaMatrix U masslessTuning)

def modeCount : ℕ := Module.finrank ℂ (LinearMap.ker (r.actualD U).mulVecLin)

theorem actual_kernel (ha : gaugeDensity r.beta U ≠ 0) (u : r.slots → ℂ) :
    orderRow u ᵥ* actualForm r U = 0 ↔ r.actualD U *ᵥ u = 0 := by
  rw [actualForm,transpose_kernel _ (skew_majorana r.beta U _ ha),majoranaMatrix,
    ← Matrix.mulVec_mulVec]
  constructor
  · intro h
    apply Matrix.mulVec_injective_of_isUnit (charge_unit r.geometry.even)
    rw [Matrix.mulVec_zero]
    exact h
  · intro h
    change charge *ᵥ (r.actualD U *ᵥ u) = 0
    rw [h,Matrix.mulVec_zero]

theorem actual_count (ha : gaugeDensity r.beta U ≠ 0) :
    nullity (actualForm r U) = modeCount r U := by
  let E : LinearMap.ker (r.actualD U).mulVecLin ≃ₗ[ℂ] radical (actualForm r U) := {
    toFun := fun u => ⟨orderRow u.val,(actual_kernel r U ha _).mpr u.property⟩
    invFun := fun z => ⟨unsort _ z.val,(actual_kernel r U ha _).mp
      (by rw [orderRow_unsort]; exact z.property)⟩
    left_inv := fun u => Subtype.ext (unsort_orderRow _)
    right_inv := fun z => Subtype.ext (orderRow_unsort _)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  exact E.finrank_eq.symm

#print axioms XuGap.OriginalMeasure.unsort_orderRow
#print axioms XuGap.OriginalMeasure.orderRow_unsort
#print axioms XuGap.OriginalMeasure.order_zero
#print axioms XuGap.OriginalMeasure.transpose_kernel
#print axioms XuGap.OriginalMeasure.actual_kernel
#print axioms XuGap.OriginalMeasure.actual_count

end XuGap.OriginalMeasure
