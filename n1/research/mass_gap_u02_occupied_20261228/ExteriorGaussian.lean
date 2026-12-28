import XuGap.ExteriorEquation
import XuGap.PhysicalCongruence

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The same ordered polynomial for auxiliary skew matrices
-/

open ExteriorAlgebra Function
variable {n k : ℕ} [NeZero n]
attribute [local instance] slot_nonzero

def gaussian (A : Op n) : Ket (Slot n) :=
  liftAlternating (fun d => (alternatingWord (orderedMatrix A) d).compLinearMap (slotMap n))

theorem gaussian_blade (A : Op n) (f : Fin k → Test (Slot n)) :
    gaussian A (blade f) =
      orderedWord (slotCount n) k (orderedMatrix A) (orderRows f) := by
  rw [gaussian,blade,liftAlternating_apply_ιMulti]
  rfl

theorem gaussian_empty (A : Op n) :
    gaussian A 1 = pfaffianOrdered (slotCount n) (orderedMatrix A) := by
  let f : Fin 0 → Test (Slot n) := fun i => i.elim0
  rw [← blade_nil f,gaussian_blade,pfaffianOrdered]
  congr 1
  exact Subsingleton.elim _ _

theorem gaussian_single (A : Op n) (u : Test (Slot n)) :
    gaussian A (raw u 1) = 0 := by
  let f : Fin 0 → Test (Slot n) := fun i => i.elim0
  rw [← blade_nil f,raw_apply,← blade_snoc,gaussian_blade]
  have e := slot_even n
  rw [Nat.even_iff] at e
  exact word_empty_degree _ _ (by omega)

theorem gaussian_contact (A : Op n) (s : Skew (orderedMatrix A)) (z : Test (Slot n))
    (a : Bra (Slot n)) :
    gaussian A (raw (z ᵥ* A) a) = gaussian A (remove z a) := by
  suffices (gaussian A).comp (raw (z ᵥ* A)) =
      (gaussian A).comp (remove z) from DFunLike.congr_fun this a
  apply blade_ext
  intro d f
  simp only [LinearMap.comp_apply]
  cases d with
  | zero => rw [blade_nil,gaussian_single,remove_empty,map_zero]
  | succ d =>
    obtain ⟨g,u,rfl⟩ : ∃ (g : Fin d → Test (Slot n)) (u : Test (Slot n)), f = Fin.snoc g u :=
      ⟨Fin.init f,f (Fin.last d),(Fin.snoc_init_self f).symm⟩
    rw [exterior_contact,raw_apply,blade_snoc,← blade_append,map_sub,map_sum]
    simp only [map_smul,gaussian_blade,smul_eq_mul]
    have h := contact_all _ (orderRows g) s (orderRow u) (orderRow z)
    rw [← ordered_vec,← ordered_extend,ordered_dot] at h
    have t (j : Fin d) : orderRow z ⬝ᵥ orderRows g j = z ⬝ᵥ g j := ordered_dot _ _
    simp only [← ordered_update,t] at h
    exact h

#print axioms XuGap.OriginalMeasure.Occupied.gaussian_blade
#print axioms XuGap.OriginalMeasure.Occupied.gaussian_empty
#print axioms XuGap.OriginalMeasure.Occupied.gaussian_single
#print axioms XuGap.OriginalMeasure.Occupied.gaussian_contact

end XuGap.OriginalMeasure.Occupied
