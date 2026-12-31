import PairedWords.RollSpin
import LatticeMove.Move

/-! The half-period motion is an actual Move, with the specified lift to spinors. -/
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

variable (h : EvenBox n) (a : Fin 4)
open LatticeMove
variable [NeZero n]

def chart : Move n where
  site := rollSites h a
  step := fun x μ => roll_advance h a μ x
  sgn := sheet a
  sgn_sq := sheet_unit a
  sgn_star := by intro x; exact sheet_real a x
  seam := by
    intro x μ
    rw [← roll_spin h a μ x]
    change spinSeam (roll h a x) μ = _
    rw [← mul_assoc,mul_mul_mul_comm,sheet_unit,sheet_unit,one_mul,one_mul]

theorem chart_inverse (U : Config n) :
    (chart h a).cfg ((chart h a).cfg U) = U := by
  funext e
  rcases e with ⟨x,μ⟩
  change U (roll h a (roll h a x),μ) = _
  rw [roll_twice]

theorem chart_positive (x : Lower n a) :
    ¬ low a ((chart h a).site x.val) :=
  fun h1 => (roll_side h a _).mp h1 x.property

theorem chart_low (x : Lower n a) : (chart h a).sgn x.val = 1 :=
  if_pos x.property

theorem chart_high (x : Lower n a) :
    (chart h a).sgn (reflect a x.val) = -1 :=
  if_neg (reflected_high h x.property)

theorem chart_spin_square (x : Site n) :
    (chart h a).sgn x * (chart h a).sgn ((chart h a).site x) = -1 := by
  change sheet a x * sheet a (roll h a x) = _
  simp only [sheet,roll_side]
  split_ifs <;> simp_all

#print axioms PairedWords.chart
#print axioms PairedWords.chart_inverse
#print axioms PairedWords.chart_positive
#print axioms PairedWords.chart_low
#print axioms PairedWords.chart_high
#print axioms PairedWords.chart_spin_square

end PairedWords
end
