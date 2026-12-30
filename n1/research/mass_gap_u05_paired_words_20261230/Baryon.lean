import PairedWords.Volume
import PairedWords.Majorana

/-! A gauge-invariant positive-half observable with three gluino insertions. -/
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

theorem rotated_field (g : Site n → SU2) (b : Bool) (x : Site n) (i : Fin 4) (j : Fin 3) :
    field (rebase F (gaugeFrame g)) b x i j =
      mix (adMatrix (g x)) (field F b x i) j := by
  simp only [field,spinor,local_change,blend,mix,Finset.smul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  module

def deltaRow (x : Lower n a) (i : Fin 4) (c : Fin 3) : TestRow n a :=
  fun j => if j = (x,i,c) then 1 else 0

def triple (x : Lower n a) (i : Fin 4) : Observable n a Unit where
  coeff _ _ := 1
  rows _ := [deltaRow x i 0,deltaRow x i 1,deltaRow x i 2]

theorem smear_delta (b : Bool) (x : Lower n a) (i : Fin 4) (c : Fin 3) :
    smear F b (deltaRow x i c) = field F b x.val i c := by
  simp [smear,deltaRow,ite_smul]

theorem triple_value (b : Bool) (x : Lower n a) (i : Fin 4) (U : Config n) :
    ordered F b (triple x i) U =
    field F b x.val i 0 * field F b x.val i 1 * field F b x.val i 2 := by
  simp [ordered,triple,smear_delta,mul_assoc]

theorem triple_supported [NeZero n] (b : Bool) (x : Lower n a) (i : Fin 4) :
    Supported b (triple x i) := by
  refine ⟨fun _ _ _ _ => rfl,fun _ => ⟨measurable_const,1,fun _ => norm_one.le⟩,?_⟩
  intro G hg g U
  rw [triple_value,triple_value,rotated_field,rotated_field,rotated_field]
  exact (oriented_product (f := field G b x.val i)
    (fun j k => ac_field hg b _ _ _ _ j k) (g x.val)).symm

#print axioms PairedWords.rotated_field
#print axioms PairedWords.deltaRow
#print axioms PairedWords.triple
#print axioms PairedWords.smear_delta
#print axioms PairedWords.triple_value
#print axioms PairedWords.triple_supported

end PairedWords
end
