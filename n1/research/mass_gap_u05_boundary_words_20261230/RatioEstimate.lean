import BoundaryWords.SegmentExpectation
import BoundaryWords.SeaVacuum

/-! Division by two different partition functions, with both variations accounted for. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
open ThermalWords
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
variable {a μ : Fin 4} {x y : Site n} {d k : ℕ} {U V : Config n}
variable {u β s t : ℝ}
open scoped Classical ComplexOrder
open XuGap.ActualU1SourceWellDefinedU01
variable {m β' : ℝ}

theorem segment_denominator (he : Even n) (p : 0 < m) (b : m ≤ 1)
    (a : 0 ≤ t) (e : t ≤ m) (f : 0 ≤ s) (g : s ≤ m) (β : ℝ) :
    ‖denominator (n:=n) β t - denominator (n:=n) β s‖ ≤
      ‖denominator (n:=n) β m‖ * stepCost n m t s := by
  have v := segment_integral_lip he (good_one _) p b a e f g β
  rwa [sharp_one,sharp_one,seaCost_one he p b] at v

theorem ratio_estimate {x y z w : ℂ} {r d l : ℝ} (h : 0 < l) (v : l ≤ ‖z‖)
    (j : w ≠ 0) (a : ‖x-y‖ ≤ r*B*d) (e : ‖z-w‖ ≤ r*d)
    (q : ‖y/w‖ ≤ r/l*B) :
    ‖x/z - y/w‖ ≤ (r/l * B * (1 + r/l)) * d := by
  have g := norm_pos_iff.mp (h.trans_le v)
  rw [show x/z - y/w = ((x-y) + (y/w)*(w-z))/z by field_simp; ring,norm_div]
  apply (div_le_div_of_nonneg_left (norm_nonneg _) h v).trans
  rw [div_le_iff₀ h]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_sub_rev w]
  refine (add_le_add a (mul_le_mul q e (norm_nonneg _) ((norm_nonneg _).trans q))).trans_eq ?_
  field_simp
  ring

#print axioms BoundaryWords.segment_denominator
#print axioms BoundaryWords.ratio_estimate

end BoundaryWords
end
