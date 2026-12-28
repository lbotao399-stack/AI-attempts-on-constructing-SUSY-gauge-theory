import BareSlot

/-!
# The charge form and the two signs before integration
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
variable {m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {b l r : List (Fields n)}
variable {f g : Site n → ℝ}
variable {a : Roster (physicalPlus n) m} {y : Roster P k}

open XuGap.ActualFiniteSU2OverlapU01 (chargeSpin spinJ gradingSpin)
open Matrix

def plusX (i : RootColor n) (s : Fin 2) (v : State n) :=
  ∑ t : Fin 2, spinJ (Fin.castLE (by decide : 2 ≤ 4) s) (Fin.castLE (by decide : 2 ≤ 4) t) •
    insertField (fieldUnit i (Fin.castLE (by decide : 2 ≤ 4) t)) v

def singleMass (i : RootColor n) (v : State n) :=
  (1/2:ℂ) • ∑ s : Fin 2, ∑ t : Fin 2,
    chargeSpin (Fin.castLE (by decide : 2 ≤ 4) s) (Fin.castLE (by decide : 2 ≤ 4) t) •
      plusX i s (plusX i t v)

theorem single_mass (i : RootColor n) (v : State n) :
    singleMass i v = -plusPair i v := by
  have z (u : State n) : plusX i 0 u = insertField (fieldUnit i 1) u := by
    rw [plusX,Fin.sum_univ_two]
    change (0:ℂ) • insertField (fieldUnit i 0) u + (1:ℂ) • insertField (fieldUnit i 1) u = _
    rw [zero_smul,zero_add,one_smul]
  have t (u : State n) : plusX i 1 u = -insertField (fieldUnit i 0) u := by
    rw [plusX,Fin.sum_univ_two]
    change (-1:ℂ) • insertField (fieldUnit i 0) u + (0:ℂ) • insertField (fieldUnit i 1) u = _
    rw [zero_smul,add_zero,neg_one_smul]
  have e (s t : Fin 2) :
      chargeSpin (Fin.castLE (by decide : 2 ≤ 4) s) (Fin.castLE (by decide : 2 ≤ 4) t) =
        (!![0,-1;1,0] : Matrix (Fin 2) (Fin 2) ℂ) s t := by
    fin_cases s <;> fin_cases t <;> norm_num [chargeSpin,spinJ,gradingSpin,
      Matrix.mul_apply,Fin.sum_univ_four,Fin.castLE] <;> simp only [show (2:Fin 4) = Fin.succ (Fin.succ 0) from rfl,
      show (3:Fin 4) = Fin.succ (Fin.succ (Fin.succ 0)) from rfl,
      show (2:Fin 3) = Fin.succ (Fin.succ 0) from rfl,Matrix.cons_val_succ,
      Matrix.cons_val_zero] <;> norm_num
  simp [singleMass,Fin.sum_univ_two,e,t,z]
  rw [eq_neg_of_add_eq_zero_left (insert_car (fieldUnit i 1) (fieldUnit i 0) v)]
  unfold plusPair
  module

theorem double_mass (i j : RootColor n) (v : State n) :
    singleMass i (singleMass j v) = plusPair i (plusPair j v) := by
  rw [single_mass,single_mass]
  simp [plusPair]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.single_mass
#print axioms XuGap.MagneticGrid.double_mass
