import PairedWords.Shadow
import PairedWords.Polynomial

/-! Resolve even and odd degrees without restricting the polynomial. -/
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
variable {F G : Fermions (Slot n) (Carrier (Slot n))} {b : Bool}
variable {J K : Type} [Fintype J] [Fintype K]

def parityFactor (b q : Bool) : ℂ := if q then signBit b else 1

theorem parity_next (b q : Bool) :
    signBit b * parityFactor b q = parityFactor b (!q) := by
  cases q <;> simp [parityFactor,sign_inv]

theorem Matching.row (h : Matching a b F G) (v : Row (Mode n a)) :
    bar (oneRow G v) = signBit b • antiRow F v := by
  simp only [oneRow,antiRow,map_sum,bar_smul,h _,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem Matching.list (h : Matching a b F G) (w : List (Row (Mode n a))) :
    bar (listOp G w) = parityFactor b (oddList w) • antiOp F w := by
  induction w with
  | nil =>
    simp [listOp,antiOp,oddList,parityFactor]
    exact bar.map_one'
  | cons v w ih =>
    change bar (oneRow G v * listOp G w) =
      parityFactor b (!oddList w) • (antiRow F v * antiOp F w)
    rw [map_mul,h.row,ih,smul_mul_assoc,mul_smul_comm,smul_smul,parity_next]

def mixer (b : Bool) : ℂ := (1 + signBit b * Complex.I) / 2

theorem split_eta (q : Bool) :
    eta q = mixer false * parityFactor false q + mixer true * parityFactor true q := by
  cases q <;> simp [eta,mixer,parityFactor,signBit] <;> ring

theorem rearrange (P : Poly n a J) (F : Fermions (Slot n) (Carrier (Slot n)))
    [NeZero n] (U : Config n) {M N : Fermions (Slot n) (Carrier (Slot n))}
    (h : Matching a false F M) (k : Matching a true F N) :
    rear P F U = mixer false • bar (front P M (mirror a U)) +
      mixer true • bar (front P N (mirror a U)) := by
  simp only [rear,front,map_sum,bar_smul,Finset.smul_sum,h.list,k.list,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [split_eta]
  simp only [smul_smul,← add_smul]
  congr 1
  ring

#print axioms PairedWords.parityFactor
#print axioms PairedWords.parity_next
#print axioms PairedWords.Matching.row
#print axioms PairedWords.Matching.list
#print axioms PairedWords.mixer
#print axioms PairedWords.split_eta
#print axioms PairedWords.rearrange

end PairedWords
end
