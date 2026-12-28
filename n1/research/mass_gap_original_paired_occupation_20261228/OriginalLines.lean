import XuGap.PairLabels

/-!
# The complete frame in original spin, colour and site coordinates
-/

noncomputable section
open Matrix
open scoped ComplexConjugate Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

abbrev OriginalLine (n : ℕ) := Site n × Fin 2 × Fin 3

def originalLineSlot (n : ℕ) : OriginalLine n × Fin 2 ≃ Slot n where
  toFun z := (z.1.1,spinNumber (z.1.2.1,z.2),z.1.2.2)
  invFun i := ((i.1,(spinNumber.symm i.2.1).1,i.2.2),(spinNumber.symm i.2.1).2)
  left_inv z := by simp
  right_inv i := by simp

variable {n : ℕ}

def lineSign (x : OriginalLine n) : ℤ := if x.2.1 = 0 then 1 else -1

def lineBasis (x : OriginalLine n) (a : Fin 2) : Slot n → ℂ :=
  Pi.single (originalLineSlot n (x,a)) 1

theorem lineBasis_grade (x : OriginalLine n) :
    lineBasis x 0 ᵥ* chir = (lineSign x : ℂ) • lineBasis x 0 := by
  rw [lineBasis,single_one_vecMul]
  funext i
  rcases x with ⟨y,s,c⟩
  rcases i with ⟨z,t,d⟩
  by_cases h : y = z ∧ c = d
  · rcases h with ⟨rfl,rfl⟩
    fin_cases s <;> fin_cases t <;>
      norm_num [chir,ActualFiniteSU2OverlapU01.liftSpin,originalLineSlot,spinNumber,
        finProdFinEquiv,lineSign,Pi.single_apply,gradingSpin,Matrix.cons_val_succ]
  simp [chir,ActualFiniteSU2OverlapU01.liftSpin,originalLineSlot,h,Pi.single_apply,
    show ¬(z = y ∧ t = spinNumber (s,0) ∧ d = c) from fun a =>
      h ⟨a.1.symm,a.2.2.symm⟩]

def physicalLabel (x : OriginalLine n) : PairLabel n where
  row := lineBasis x 0
  sign := lineSign x
  unit := by unfold lineSign; split <;> simp
  grade := lineBasis_grade x

theorem physicalLabel_mate [NeZero n] (x : OriginalLine n) :
    (physicalLabel x).mate = lineBasis x 1 := by
  have hs : star (lineBasis x 0) = lineBasis x 0 := by
    funext i
    simp [lineBasis,Pi.single_apply]
  change star (lineBasis x 0) ᵥ* originalJ n = _
  rw [hs,originalJ_spin,lineBasis,single_one_vecMul]
  funext i
  rcases x with ⟨y,s,c⟩
  rcases i with ⟨z,t,d⟩
  by_cases h : y = z ∧ c = d
  · rcases h with ⟨rfl,rfl⟩
    fin_cases s <;> fin_cases t <;>
      norm_num [ActualFiniteSU2OverlapU01.liftSpin,originalLineSlot,spinNumber,
        finProdFinEquiv,lineBasis,Pi.single_apply,spinJ,Matrix.cons_val_succ]
  simp [ActualFiniteSU2OverlapU01.liftSpin,originalLineSlot,h,Pi.single_apply,lineBasis,
    show ¬(z = y ∧ t = spinNumber (s,1) ∧ d = c) from fun a =>
      h ⟨a.1.symm,a.2.2.symm⟩]

end XuGap

#print axioms XuGap.lineBasis_grade
#print axioms XuGap.physicalLabel_mate
