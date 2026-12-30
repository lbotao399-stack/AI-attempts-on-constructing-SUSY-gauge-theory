import PairedWords.Anti

/-! Explicit dual CAR letters for the three-color test. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory TwistedVacuum
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualU1BlockShiftU01
variable {n : ℕ} {a : Fin 4}
variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable (F : Fermions (Slot n) A)

def dual (x : Site n) (i : Fin 4) (c : Fin 3) : A :=
  if i.val < 2 then
    (-Complex.I * orientation i) • letter F (false,x,partner i,c)
  else (-Complex.I) • letter F (true,x,i,c)

theorem orient_sq (i : Fin 4) : orientation i * orientation i = 1 := by
  fin_cases i <;> norm_num [orientation]

theorem dual_contact (hf : Filled F occupation) (b : Bool) (x : Site n) (i : Fin 4)
    (j k : Fin 3) : ac (dual F x i j) (field F b x i k) = if j = k then 1 else 0 := by
  by_cases e : i.val < 2
  · have t : (-Complex.I * orientation i) * (Complex.I * orientation i) = 1 := by
      rw [mul_mul_mul_comm,orient_sq,neg_mul,Complex.I_mul_I,neg_neg,mul_one]
    rw [dual,if_pos e,field,spinor,ac_scale,scale_ac,add_ac,scale_ac,scale_ac,
      ac_letter hf,ac_letter hf]
    by_cases c : j = k <;>
      simp only [contraction,Prod.mk.injEq,takeC,decide_eq_true e,c,ne_eq,
        Bool.false_eq_true,not_false_eq_true,not_true_eq_false,false_and,true_and,
        ite_false,ite_true,zero_smul,one_smul,smul_zero,Bool.or_true,zero_add,add_zero]
    · rw [smul_smul Complex.I,smul_smul,t,one_smul]
  · rw [dual,if_neg e,field,spinor,ac_scale,scale_ac,add_ac,scale_ac,scale_ac,
      ac_letter hf,ac_letter hf]
    by_cases c : j = k <;> simp [contraction,c,takeD,e,← neg_smul,smul_smul]

#print axioms PairedWords.dual
#print axioms PairedWords.orient_sq
#print axioms PairedWords.dual_contact

end PairedWords
end
