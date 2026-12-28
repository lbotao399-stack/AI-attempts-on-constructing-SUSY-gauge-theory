import CarVector
import SourceMissing

/-!
# The occupation Hilbert space in the actual ordered regulator coordinates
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

abbrev fullCount (n : ℕ) := Fintype.card (Slot n)
abbrev State (n : ℕ) := Grid (Occupation (fullCount n)) ℂ

def coefficients (n : ℕ) : Fields n →ₗ[ℂ] (Fin (fullCount n) → ℂ) where
  toFun v := fun i => flatten n v ((Fintype.equivFin (Slot n)).symm i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coefficient_inner (u v : Fields n) :
    (∑ i, star (coefficients n u i)*coefficients n v i) = ⟪u,v⟫_ℂ := by
  rw [flatten_inner,dotProduct]
  exact Equiv.sum_comp (Fintype.equivFin (Slot n)).symm
    (fun i => star (flatten n u i) * flatten n v i)

theorem fock_coordinates_norm (v : Fields n) :
    particleEnergy (coefficients n v) = ‖v‖^2 := by
  rw [flatten_norm_sq]
  exact Equiv.sum_comp (Fintype.equivFin (Slot n)).symm (fun i => ‖flatten n v i‖^2)

theorem state_norm (f : State n) : energy (asSite f) = ‖f‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

theorem state_inner (f g : State n) : occupationInner (asSite f) (asSite g) = ⟪f,g⟫_ℂ := by
  rw [PiLp.inner_apply]
  simp only [occupationInner,RCLike.inner_apply']
  rfl

def insertField (v : Fields n) : State n →ₗ[ℂ] State n :=
  asSite.symm.toLinearMap.comp ((createVec (coefficients n v)).comp asSite.toLinearMap)

def eraseField (v : Fields n) : State n →ₗ[ℂ] State n :=
  asSite.symm.toLinearMap.comp ((annihilateVec (coefficients n v)).comp asSite.toLinearMap)

theorem insert_eval (v : Fields n) (f : State n) :
    asSite (insertField v f) = createVec (coefficients n v) (asSite f) := rfl

theorem erase_eval (v : Fields n) (f : State n) :
    asSite (eraseField v f) = annihilateVec (coefficients n v) (asSite f) := rfl

theorem insert_adjoint (v : Fields n) (f g : State n) :
    ⟪insertField v f,g⟫_ℂ = ⟪f,eraseField v g⟫_ℂ := by
  rw [←state_inner,←state_inner,insert_eval,erase_eval,createVec_adjoint]

theorem erase_adjoint (v : Fields n) (f g : State n) :
    ⟪eraseField v f,g⟫_ℂ = ⟪f,insertField v g⟫_ℂ := by
  rw [←state_inner,←state_inner,insert_eval,erase_eval,annihilateVec_adjoint]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.coefficient_inner
#print axioms XuGap.MagneticGrid.fock_coordinates_norm
#print axioms XuGap.MagneticGrid.state_norm
#print axioms XuGap.MagneticGrid.state_inner
#print axioms XuGap.MagneticGrid.insert_eval
#print axioms XuGap.MagneticGrid.erase_eval
#print axioms XuGap.MagneticGrid.insert_adjoint
#print axioms XuGap.MagneticGrid.erase_adjoint
