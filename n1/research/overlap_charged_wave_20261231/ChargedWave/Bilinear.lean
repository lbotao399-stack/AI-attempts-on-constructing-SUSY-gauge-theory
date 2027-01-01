import SparseRunning.Selected
import LatticeDag.Compact

/-! Both slots of the same original two-point function. The order and the profiles stay fixed. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.NameList
open SparseRunning
namespace ChargedWave

variable {tr : Trajectory} (R : Renormalization tr) (i N : ℕ) (f g : Test)

theorem update_fst (x y z : Label) : update ![x,y] (0 : Fin 2) z = ![z,y] := by
  funext j
  fin_cases j <;> simp [Function.update]

theorem update_snd (x y z : Label) : update ![x,y] (1 : Fin 2) z = ![x,z] := by
  funext j
  fin_cases j <;> simp [Function.update]

def second (x : Label) : Label →ₗ[ℂ] ℂ where
  toFun y := R.corr i N ![x,y] ![f,g]
  map_add' y z := by
    simpa only [update_snd] using Compact.corr_add_left R i N ![x,y] ![f,g] 1 y z
  map_smul' c y := by
    simpa only [update_snd, RingHom.id_apply, smul_eq_mul] using
      Compact.corr_smul_left R i N ![x,y] ![f,g] 1 c y

def orderedForm : Label →ₗ[ℂ] Label →ₗ[ℂ] ℂ where
  toFun := second R i N f g
  map_add' x y := by
    ext z
    simpa only [update_fst] using Compact.corr_add_left R i N ![x,z] ![f,g] 0 x y
  map_smul' c x := by
    ext z
    simpa only [update_fst, RingHom.id_apply, smul_eq_mul] using
      Compact.corr_smul_left R i N ![x,z] ![f,g] 0 c x

theorem orderedForm_apply (x y : Label) :
    orderedForm R i N f g x y = R.corr i N ![x,y] ![f,g] := rfl

end ChargedWave

#print axioms ChargedWave.update_fst
#print axioms ChargedWave.update_snd
#print axioms ChargedWave.orderedForm_apply
