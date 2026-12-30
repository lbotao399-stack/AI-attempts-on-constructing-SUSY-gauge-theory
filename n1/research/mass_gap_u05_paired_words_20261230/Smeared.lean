import PairedWords.Anti
import PairedWords.Interpret

/-! Arbitrary complex smearing over all lower-half sites, spins and colors. -/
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

abbrev TestRow (n : ℕ) (a : Fin 4) := Mode n a → ℂ

def expand (b : Bool) (f : TestRow n a) : Row (Mode n a) :=
  ∑ i, f i • encode b i.1 i.2.1 i.2.2

def smear (b : Bool) (f : TestRow n a) : A :=
  ∑ i, f i • field F b i.1.val i.2.1 i.2.2

def theta (b : Bool) (f : TestRow n a) : A :=
  ∑ i, conj (f i) • thetaField F b i.1 i.2.1 i.2.2

theorem read_expand (b : Bool) (f : TestRow n a) :
    oneRow F (expand b f) = smear F b f := by
  simp only [expand,read_sum,read_scale,encoded,smear]

theorem theta_expand (b : Bool) (f : TestRow n a) :
    Complex.I • antiRow F (expand b f) = theta F b f := by
  rw [expand,anti_sum,Finset.smul_sum,theta]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [anti_scale,smul_comm,theta_encoded]

theorem ac_smeared (h : Filled F occupation) (b : Bool) (f g : TestRow n a) :
    ac (smear F b f) (smear F b g) = 0 := by
  simp only [smear,ac_sum,sum_ac,ac_scale,scale_ac,ac_field h,smul_zero,Finset.sum_const_zero]

theorem ac_reflected (h : Filled F occupation) (b : Bool) (f g : TestRow n a) :
    ac (theta F b f) (theta F b g) = 0 := by
  simp only [theta,ac_sum,sum_ac,ac_scale,scale_ac,ac_theta h,smul_zero,Finset.sum_const_zero]

#print axioms PairedWords.TestRow
#print axioms PairedWords.expand
#print axioms PairedWords.smear
#print axioms PairedWords.theta
#print axioms PairedWords.read_expand
#print axioms PairedWords.theta_expand
#print axioms PairedWords.ac_smeared
#print axioms PairedWords.ac_reflected

end PairedWords
end
