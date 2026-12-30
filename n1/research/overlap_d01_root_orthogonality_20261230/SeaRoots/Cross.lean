import SeaRoots.Labels
import SeaRoots.Signed

/-! Vanishing of the full complex crossed two-field read at distinct root labels. One change of variables acts on both rows and on the intervening resolvent. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoots

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)


include hs in
theorem crossed {i j : Label s.reference.geometry.n} (hne : i ≠ j)
    {f w : Family s} (hf : Rooted i f) (hw : Rooted j w) : mixed s f w = 0 := by
  obtain ⟨t,hi,hj⟩ := separate hne
  have he (U : Field s) :
      weight s f w (gauge (twist t) U) = -weight s f w U := by
    unfold weight
    rw [invariant_sea]
    by_cases hu : sea s U = 0
    · simp [hu]
    have a : pairing (turn (twist t) (center U s.mass)) (-pull (twist t) (f U))
        (pull (twist t) (w U)) = -pairing (center U s.mass) (f U) (w U) := by
      rw [← pair_turn (twist t) (center U s.mass) (f U) (w U)]
      exact neg_dotProduct _ _
    rw [hf t U,hw t U,hi,hj,neg_one_smul,one_smul,
      ← turn_center (twist t) (sea_active s hs hu),a,mul_neg]
  have q := (gauge_integral (twist t) (weight s f w)).symm
  simp_rw [he] at q
  rw [integral_neg] at q
  have z : (∫ U, weight s f w U ∂linkMeasure s.reference.geometry.n) = 0 := by
    linear_combination (1/2:ℂ) * q
  rw [mixed,links,z,zero_div]

include hs in
theorem ordered_zero {i j : Label s.reference.geometry.n} (hne : i ≠ j)
    {f w : Family s} (hf : Rooted i f) (hw : Rooted j w) : physical s f w = 0 := by
  rw [original hs,crossed hs hne hf hw,neg_zero]

#print axioms XuGap.SeaRoots.crossed
#print axioms XuGap.SeaRoots.ordered_zero

end XuGap.SeaRoots
