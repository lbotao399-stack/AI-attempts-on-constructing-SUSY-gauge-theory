import PairedWords.Deltas
import PairedWords.Weights
import PairedWords.MatrixS

/-! The physical Majorana columns and their reflected partners. -/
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

def spinor (b : Bool) (x : Site n) (i : Fin 4) (c : Fin 3) : A :=
  takeD b i • letter F (false,x,i,c) +
    takeC b i • letter F (true,x,partner i,c)

def field (b : Bool) (x : Site n) (i : Fin 4) (c : Fin 3) : A :=
  Complex.I • spinor F b x i c

def encode (b : Bool) (x : Lower n a) (i : Fin 4) (c : Fin 3) : Row (Mode n a) :=
  Complex.I • (takeD b i • point (false,x,i,c) + takeC b i • point (true,x,partner i,c))

def thetaField (b : Bool) (x : Lower n a) (i : Fin 4) (c : Fin 3) : A :=
  ∑ j, signedS a i j • field F b (reflect a x.val) j c

theorem encoded (b : Bool) (x : Lower n a) (i : Fin 4) (c : Fin 3) :
    oneRow F (encode b x i c) = field F b x.val i c := by
  simp only [encode,read_scale,read_add,point_read,symbol,field,spinor]

theorem theta_reduced (b : Bool) (x : Lower n a) (i : Fin 4) (c : Fin 3) :
    thetaField F b x i c =
      factorS a i • field F b (reflect a x.val) (target a i) c := by
  simp [thetaField,spin_entry,ite_smul]

theorem theta_encoded (b : Bool) (x : Lower n a) (i : Fin 4) (c : Fin 3) :
    Complex.I • antiRow F (encode b x i c) = thetaField F b x i c := by
  rw [theta_reduced,encode,anti_scale,Complex.conj_I,smul_smul]
  simp only [Complex.I_mul_I,mul_neg,neg_neg,one_smul,anti_add,anti_scale,point_anti,
    real_D,real_C,anti,holePhase,phaseBy,reflectPair,Bool.false_eq_true,ite_false,
    ite_true,Bool.not_true,Bool.not_false,field,spinor,target_partner,smul_add,smul_smul]
  rw [add_comm]
  congr 1
  · congr 1
    rw [mul_left_comm (factorS a i),← weight_remove]
    ring
  · congr 1
    rw [mul_left_comm (factorS a i),← weight_create]
    ring

#print axioms PairedWords.spinor
#print axioms PairedWords.field
#print axioms PairedWords.encode
#print axioms PairedWords.thetaField
#print axioms PairedWords.encoded
#print axioms PairedWords.theta_reduced
#print axioms PairedWords.theta_encoded

end PairedWords
end
