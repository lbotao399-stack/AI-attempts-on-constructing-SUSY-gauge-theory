import ExactContacts.Read
import XuGap.SaturatedWord
import XuGap.PhysicalModes

/-!
# Exact saturation at either chirality

The activation test below concerns the unnormalized insertion at the
actual skew matrix. The orientation is fixed by slotOrder. Compare
XuGap.PhysicalModes and XuGap.ModeSaturation for the untwisted case.
-/

noncomputable section
open scoped Matrix ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap
namespace ExactContacts.Marked

variable {n : ℕ}

variable {D G : Op n} {l : List (Slot n)}

def Sees (D : Op n) (l : List (Slot n)) : Prop :=
  ∀ z : Test (Slot n), D *ᵥ z = 0 → (∀ i ∈ l, z i = 0) → z = 0

variable (h : GW D G)
include h

theorem order_kernel (z : Test (Slot n)) :
    orderRow z ᵥ* orderedMatrix (charge * D) = 0 ↔ D *ᵥ z = 0 := by
  rw [transpose_kernel _ (skew_ordered h.skew),← Matrix.mulVec_mulVec,charge_cancel]

theorem order_count :
    nullity (orderedMatrix (charge * D)) = Module.finrank ℂ (LinearMap.ker D.mulVecLin) := by
  let E : LinearMap.ker D.mulVecLin ≃ₗ[ℂ] radical (orderedMatrix (charge * D)) := {
    toFun := fun z => ⟨orderRow z.val,(order_kernel h _).mpr z.property⟩
    invFun := fun z => ⟨unsort _ z.val,(order_kernel h _).mp
      (by rw [orderRow_unsort]; exact z.property)⟩
    left_inv := fun z => Subtype.ext (unsort_orderRow _)
    right_inv := fun z => Subtype.ext (orderRow_unsort _)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  exact E.finrank_eq.symm

theorem detects_sources (b : Sees D l) :
    Detects (orderedMatrix (charge * D)) (orderRows (sources l.reverse)) := by
  intro z hz t
  have u : D *ᵥ unsort n z = 0 := by rw [← order_kernel h,orderRow_unsort]; exact hz
  have v : unsort n z = 0 := by
    apply b _ u
    intro i e
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (List.mem_reverse.mpr e)
    rw [← dotProduct_single_one (unsort n z) (l.reverse.get j),← ordered_dot,orderRow_unsort]
    exact t j
  rw [← orderRow_unsort z,v]
  rfl

variable [NeZero n]
attribute [local instance] slot_nonzero

theorem silent : SilentBelow (Module.finrank ℂ (LinearMap.ker D.mulVecLin))
    (gaussian (charge * D)) := by
  intro k t f
  rw [gaussian_blade]
  exact unsaturated_zero _ (skew_ordered h.skew) _ (slot_even _) ((order_count h).symm ▸ t)

theorem first_value (k : Module.finrank ℂ (LinearMap.ker D.mulVecLin) = l.length) :
    gaussian (charge * D) (stack l) = orderedWord (slotCount n) l.reverse.length
      (orderedMatrix (charge * D)) (orderRows (sources l.reverse)) := by
  rw [read_stack,← gaussian_blade]
  exact direct_leading _ _ _ (silent h) _ (by rw [List.length_reverse,k]) _

theorem activated (k : Module.finrank ℂ (LinearMap.ker D.mulVecLin) = l.length) (b : Sees D l) :
    gaussian (charge * D) (stack l) ≠ 0 := by
  rw [first_value h k]
  exact (saturation_iff _ (skew_ordered h.skew) _ (slot_even _)
    (by rw [order_count h,k,List.length_reverse])).mpr (detects_sources h b)

theorem active_iff (p : Pure G l) :
    gaussian (charge * D) (stack l) ≠ 0 ↔
      Module.finrank ℂ (LinearMap.ker D.mulVecLin) = l.length ∧ Sees D l :=
  ⟨fun a => ⟨exact_count h p a,fun _ u v => detects h a u v⟩,
    fun a => activated h a.1 a.2⟩

end ExactContacts.Marked
