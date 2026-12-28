import XuGap.WholePairs

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The signed physical coordinate line
-/

variable {n : ℕ}

def spinGrade (i : Fin 4) : ℂ := gradingSpin i i

theorem spinGrade_sq (i : Fin 4) : spinGrade i * spinGrade i = 1 := by
  fin_cases i <;> norm_num [spinGrade,gradingSpin]

theorem spinGrade_real (i : Fin 4) : conj (spinGrade i) = spinGrade i := by
  fin_cases i <;> norm_num [spinGrade,gradingSpin]

theorem grading_entry (i j : Fin 4) :
    gradingSpin i j = if i = j then spinGrade i else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

theorem unit_chir (i : Slot n) : unitRow i ᵥ* chir = spinGrade i.2.1 • unitRow i := by
  rw [unitRow,Matrix.single_one_vecMul]
  funext j
  simp only [chir,liftSpin,grading_entry,Pi.smul_apply,smul_eq_mul,Pi.single_apply,
    Prod.ext_iff,mul_ite,mul_one,mul_zero]
  split_ifs <;> first | rfl | tauto

def coordinate (i : Slot n) : Line n where
  row := unitRow i
  sign := spinGrade i.2.1
  square := spinGrade_sq _
  real := spinGrade_real _
  chiral := unit_chir i

theorem coordinate_charge (i : Slot n) :
    unitRow i ᵥ* charge = -(coordinate i).sign • partner (unitRow i) := by
  have t := (coordinate i).mate
  change partner (unitRow i) ᵥ* chir = _ at t
  have u : (fun j => conj (unitRow i j)) = unitRow i := by
    funext j
    simp [unitRow,Pi.single_apply]
  rw [charge_factor,← Matrix.vecMul_vecMul,Matrix.vecMul_neg,Matrix.neg_vecMul]
  have d : unitRow i ᵥ* liftSpin spinJ = partner (unitRow i) := by
    rw [partner,u]
  rw [d,t,neg_smul]
  rfl

theorem coordinate_put (i : Slot n) (a : Bra (Slot n)) :
    (coordinate i).put a =
      centered charge (unitRow i ᵥ* charge) (centered charge (unitRow i) a) := by
  rw [Line.put_apply,coordinate_charge,map_smul,LinearMap.smul_apply]
  rfl

#print axioms XuGap.OriginalMeasure.Occupied.spinGrade_sq
#print axioms XuGap.OriginalMeasure.Occupied.spinGrade_real
#print axioms XuGap.OriginalMeasure.Occupied.grading_entry
#print axioms XuGap.OriginalMeasure.Occupied.unit_chir
#print axioms XuGap.OriginalMeasure.Occupied.coordinate_charge
#print axioms XuGap.OriginalMeasure.Occupied.coordinate_put

end XuGap.OriginalMeasure.Occupied
