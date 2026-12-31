import ThermalWords.Saturated
import ThermalWords.MassEquation

/-! The saturated word turns a one-body insertion into a trace, including its off-diagonal entries. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01
open TwistedVacuum PairedWords
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable (F : Fermions (Slot n) A)
open XuGap.ActualU2SpinReality
variable {H : Op n}
variable {K : A} {R : Op n}

theorem create_full (h : Filled F occupation) (i j : Slot n) :
    ac (F.creation i) (col F true j) = if i = j then Complex.I • (1:A) else 0 := by
  rcases j with ⟨x,b,d⟩
  have c := ac_letter h (true,i) (false,x,b,d)
  have d' := ac_letter h (true,i) (true,x,partner b,d)
  rw [complete_col,partner_create,scale_ac,add_ac,scale_ac]
  simp only [letter,ite_true,Bool.false_eq_true,ite_false,contraction,
    ne_eq,not_false_eq_true,true_and,not_true_eq_false,false_and] at c d'
  simp [c,d',ite_smul]

theorem saturated_full (h : Filled F occupation) (i j : Slot n) (K : A) :
    top (col F true) * F.creation i * (col F true j * K) =
      if i = j then Complex.I • (top (col F true) * K) else 0 := by
  have e := congrArg (fun X => top (col F true) * X * K) (create_full F h i j)
  simp only [ac,mul_add,add_mul,← mul_assoc,top_right F h,zero_mul,add_zero,ite_mul,
    mul_ite,mul_zero,mul_smul_comm,smul_mul_assoc,mul_one] at e
  rw [← mul_assoc]
  exact e

theorem current (h : Filled F occupation)
    (e : rows R (fullColumn F K) = fun i => Complex.I • (F.removal i * K))
    (i j : Slot n) :
    top (col F true) * F.creation i * (F.removal j * K) = R j i • (top (col F true) * K) := by
  apply smul_right_injective _ Complex.I_ne_zero
  dsimp only
  rw [← mul_smul_comm Complex.I,← congrFun e j]
  simp only [rows,fullColumn,Finset.mul_sum,mul_smul_comm,saturated_full F h]
  simp [ite_smul,smul_comm Complex.I]

#print axioms ThermalWords.create_full
#print axioms ThermalWords.saturated_full
#print axioms ThermalWords.current

end ThermalWords
end
