import CarFields

/-!
# Vacuum, ordered products and the exclusion identity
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

def vacuum (n : ℕ) : State n := asSite.symm (Pi.single (fun _ => false) 1)

theorem vacuum_value (o : Occupation (fullCount n)) :
    asSite (vacuum n) o = if o = (fun _ => false) then 1 else 0 := by
  change (Pi.single (fun _ => false) (1:ℂ) : Fock (fullCount n)) o = _
  rw [Pi.single_apply]

theorem vacuum_norm (n : ℕ) : ‖vacuum n‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [←state_norm,energy,sum_eq_single (fun _ => false)]
  · simp [vacuum_value]
  · intro o _ h
    simp [vacuum_value,h]
  · simp

theorem vacuum_erase (v : Fields n) : eraseField v (vacuum n) = 0 := by
  apply asSite.injective
  rw [erase_eval,annihilateVec,LinearMap.sum_apply,map_zero]
  apply sum_eq_zero
  intro i _
  rw [LinearMap.smul_apply]
  suffices e : annihilateLinear i (asSite (vacuum n)) = 0 by rw [e,smul_zero]
  funext o
  have a : Function.update o i true ≠ (fun _ => false) := by
    intro h
    have b := congrFun h i
    simp at b
  change annihilate i (asSite (vacuum n)) o = 0
  simp [annihilate,vacuum_value,a]

def filled : List (Fields n) → State n
  | [] => vacuum n
  | v::l => insertField v (filled l)

theorem filled_erase (l : List (Fields n)) (u : Fields n) (h : ∀ v ∈ l, ⟪u,v⟫_ℂ = 0) :
    eraseField u (filled l) = 0 := by
  induction l with
  | nil => exact vacuum_erase _
  | cons v l ih =>
    have e := field_car u v (filled l)
    rw [ih (fun w hw => h w (List.mem_cons_of_mem _ hw)),map_zero,add_zero,
      h v List.mem_cons_self,zero_smul] at e
    exact e

theorem insert_empty (v : Fields n) (f : State n) (a : ‖v‖ = 1) (e : eraseField v f = 0) :
    ‖insertField v f‖ = ‖f‖ := by
  have h : ‖insertField v f‖^2+‖eraseField v f‖^2 = ‖v‖^2*‖f‖^2 := by
    rw [←state_norm,←state_norm,←state_norm,insert_eval,erase_eval,←fock_coordinates_norm]
    exact vector_car_energy _ _
  rw [e,norm_zero,zero_pow (by decide : 2≠0),add_zero,a,one_pow,one_mul] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem filled_norm (l : List (Fields n)) (a : ∀ v ∈ l, ‖v‖ = 1)
    (o : l.Pairwise fun u v => ⟪u,v⟫_ℂ = 0) : ‖filled l‖ = 1 := by
  induction l with
  | nil => exact vacuum_norm _
  | cons v l ih =>
    rw [List.pairwise_cons] at o
    rw [filled,insert_empty v _ (a v List.mem_cons_self) (filled_erase _ _ o.1)]
    exact ih (fun u h => a u (List.mem_cons_of_mem _ h)) o.2

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.vacuum_value
#print axioms XuGap.MagneticGrid.vacuum_norm
#print axioms XuGap.MagneticGrid.vacuum_erase
#print axioms XuGap.MagneticGrid.filled_erase
#print axioms XuGap.MagneticGrid.insert_empty
#print axioms XuGap.MagneticGrid.filled_norm
