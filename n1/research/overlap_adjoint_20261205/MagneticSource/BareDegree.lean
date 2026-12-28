import TwistDensity

/-!
# Exact degree selection in the full microscopic Fock space
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
variable {m k : ℕ}
variable {P : Submodule ℂ (Fields n)}
variable {l r : List (Fields n)}

theorem one_erase (u : Fields n) (r : List (Fields n)) (F : State n →ₗ[ℂ] ℂ)
    (h : ∀ t : List (Fields n), t.length+1=r.length → F (filled t) = 0) :
    F (eraseField u (filled r)) = 0 := by
  induction r generalizing F with
  | nil => rw [filled,vacuum_erase,map_zero]
  | cons v r ih =>
    have a := ih (F.comp (insertField v)) (fun s e => h (v::s) (by simp [e]))
    rw [LinearMap.comp_apply] at a
    rw [filled,eq_sub_of_add_eq (field_car u v (filled r)),map_sub,map_smul,h r rfl,
      smul_zero,a,sub_zero]

theorem degree_zero (l r : List (Fields n)) (h : l.length ≠ r.length) :
    ⟪filled l,filled r⟫_ℂ = 0 := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => exact (h rfl).elim
    | cons u t =>
      rw [filled,filled,←erase_adjoint,vacuum_erase,inner_zero_left]
  | cons v l ih =>
    rw [filled,insert_adjoint]
    exact one_erase v r (innerₛₗ ℂ (filled l)) fun t e =>
      ih t (fun a => h (by simp only [List.length_cons,a,e]))

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.one_erase
#print axioms XuGap.MagneticGrid.degree_zero
