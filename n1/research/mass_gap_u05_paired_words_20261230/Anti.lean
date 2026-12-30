import PairedWords.Brackets
import PairedWords.Column

/-! Each of the two physical columns anticommutes with itself, including coincident rows. -/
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
variable {F : Fermions (Slot n) A}

theorem partner_eq (i j : Fin 4) : i = partner j ↔ partner i = j := by
  constructor <;> intro e
  · rw [e,partner_twice]
  · rw [← e,partner_twice]

theorem ac_spinor (h : Filled F occupation) (b : Bool)
    (x y : Site n) (i j : Fin 4) (c d : Fin 3) :
    ac (spinor F b x i c) (spinor F b y j d) = 0 := by
  simp only [spinor,ac_add,add_ac,ac_scale,scale_ac,ac_letter h,
    contraction,Prod.mk.injEq,partner_eq i j,ne_eq,not_true_eq_false,
    Bool.false_eq_true,Bool.true_eq_false,not_false_eq_true,false_and,true_and,
    ite_false,zero_smul,smul_zero,zero_add,add_zero]
  by_cases e : x = y ∧ partner i = j ∧ c = d
  · rw [if_pos e,e.2.1.symm]
    simp only [one_smul,smul_smul,← add_smul]
    rw [mul_comm (takeD b (partner i)),mul_comm (takeC b (partner i)),add_comm,
      weight_skew,zero_smul]
  · simp [e]

theorem ac_field (h : Filled F occupation) (b : Bool)
    (x y : Site n) (i j : Fin 4) (c d : Fin 3) :
    ac (field F b x i c) (field F b y j d) = 0 := by
  rw [field,field,ac_scale,scale_ac,ac_spinor h,smul_zero,smul_zero]

theorem ac_theta (h : Filled F occupation) (b : Bool)
    (x y : Lower n a) (i j : Fin 4) (c d : Fin 3) :
    ac (thetaField F b x i c) (thetaField F b y j d) = 0 := by
  rw [theta_reduced,theta_reduced,ac_scale,scale_ac,ac_field h,smul_zero,smul_zero]

#print axioms PairedWords.partner_eq
#print axioms PairedWords.ac_spinor
#print axioms PairedWords.ac_field
#print axioms PairedWords.ac_theta

end PairedWords
end
