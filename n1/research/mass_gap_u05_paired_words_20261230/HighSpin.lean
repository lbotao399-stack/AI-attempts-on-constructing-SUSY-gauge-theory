import PairedWords.HalfPeriod
import PairedWords.MoveHeat
import PairedWords.Smeared

/-! In physical coordinates the ordered fields are on the high half. The mirror now has spin matrix C γ. -/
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

variable [NeZero n] (h : EvenBox n)
variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A] (F : Fermions (Slot n) A)

theorem chart_field (b : Bool) (x : Site n) (i : Fin 4) (c : Fin 3) :
    field (transported (chart h a) F) b x i c =
      sheet a x • field F b (roll h a x) i c := by
  simp only [field,spinor,transported_letter]
  have e (j : Fin 4) : (chart h a).slot (x,j,c) = (roll h a x,j,c) := rfl
  simp only [e,show (chart h a).sgn x = sheet a x from rfl]
  rw [smul_comm (takeD b i) (sheet a x),smul_comm (takeC b i) (sheet a x),
    ← smul_add,smul_comm Complex.I (sheet a x)]

def upRow (b : Bool) (f : TestRow n a) : A :=
  ∑ j, f j • field F b (roll h a j.1.val) j.2.1 j.2.2

def downRow (b : Bool) (f : TestRow n a) : A :=
  ∑ j, conj (f j) • ∑ r, (chargeSpin * gammaSpin a) j.2.1 r •
    field F b (reflect a (roll h a j.1.val)) r j.2.2

theorem upRow_eq (b : Bool) (f : TestRow n a) :
    smear (transported (chart h a) F) b f = upRow h F b f := by
  unfold smear upRow
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [chart_field,sheet,if_pos j.1.property,one_smul]

theorem downRow_eq (b : Bool) (f : TestRow n a) :
    theta (transported (chart h a) F) b f = downRow h F b f := by
  unfold theta downRow
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  unfold thetaField
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [chart_field,sheet,if_neg (reflected_high h j.1.property),roll_reflect,
    signedS,Matrix.neg_apply,neg_one_smul,neg_smul,smul_neg,neg_neg]

#print axioms PairedWords.chart_field
#print axioms PairedWords.upRow
#print axioms PairedWords.downRow
#print axioms PairedWords.upRow_eq
#print axioms PairedWords.downRow_eq

end PairedWords
end
