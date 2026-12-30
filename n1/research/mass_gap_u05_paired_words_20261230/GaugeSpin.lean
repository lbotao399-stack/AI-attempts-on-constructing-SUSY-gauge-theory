import PairedWords.GaugeHop

/-! All covariant spin differences intertwine the same frame on slots in the antiperiodic box. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory TwistedVacuum
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualU1GaugeContinuityU01 XuGap.ActualU1WilsonFrameU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.Exchange
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open LatticeMove
variable {n : ℕ} [NeZero n] (g : Site n → SU2) (U : Config n)

theorem shift_gauge (μ : Fin 4) :
    shift (gauge ∅ g U) μ = gaugeFrame g * shift U μ * star (gaugeFrame g) := by
  simpa [walk] using walk_gauge ∅ g U μ

theorem diff_gauge (μ : Fin 4) :
    wilsonDiff (gauge ∅ g U) μ = gaugeFrame g * wilsonDiff U μ * star (gaugeFrame g) := by
  simp only [wilsonDiff,shift_gauge,star_mul,star_star,mul_smul_comm,
    smul_mul_assoc,mul_sub,sub_mul,Matrix.mul_assoc]

theorem spin_gauge (ds : List (Fin 4)) :
    spinDiffs (gauge ∅ g U) ds = gaugeFrame g * spinDiffs U ds * star (gaugeFrame g) := by
  induction ds with
  | nil => simp only [spinDiffs,List.foldr_nil,mul_one,frame_out]
  | cons μ ds ih =>
    change wilsonDiff (gauge ∅ g U) μ * spinDiffs (gauge ∅ g U) ds =
      gaugeFrame g * (wilsonDiff U μ * spinDiffs U ds) * star (gaugeFrame g)
    have c (M : Op n) : star (gaugeFrame g) * (gaugeFrame g * M) = M := by
      rw [← Matrix.mul_assoc,frame_in,one_mul]
    rw [diff_gauge,ih]
    simp only [Matrix.mul_assoc,c]

#print axioms PairedWords.shift_gauge
#print axioms PairedWords.diff_gauge
#print axioms PairedWords.spin_gauge

end PairedWords
end
