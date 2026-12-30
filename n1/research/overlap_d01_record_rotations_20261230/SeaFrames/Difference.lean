import SeaFrames.Invariant

/-! A two-test estimate in the original variation measure. It controls exceptional sets after weighting by the word, without a vacuum-probability comparison. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFrames

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {f w v : Family s}
variable {A B C : ℝ}
variable {i j t : Label s.reference.geometry.n}
variable {Y : Type*} [mY : MeasurableSpace Y] {R : Field s × ℝ → Y}

include hs in
theorem difference_bound (hf : Controlled s f A) (hw : Controlled s w B)
    {q r : Spectator s} (hq : Measurable q) (hr : Measurable r)
    (bq : ∀ p, ‖q p‖ ≤ 1) (br : ∀ p, ‖r p‖ ≤ 1) :
    ‖value s f w q - value s f w r‖ ≤ ∫ p, ‖q p - r p‖ ∂variation s f w := by
  have hd := direction_int hs hf hw
  rw [represent hs hf hw hq bq, represent hs hf hw hr br,
    ← integral_sub (hd.bdd_mul hq.aestronglyMeasurable ⟨1,bq⟩)
      (hd.bdd_mul hr.aestronglyMeasurable ⟨1,br⟩)]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [← sub_mul, norm_mul, direction_norm, mul_one]

include hs in
theorem twist_cost (hf : Controlled s f A) (hw : Controlled s w B)
    (fi : Rooted i f) (wj : Rooted j w) (hi : tone t i = -1) (hj : tone t j = 1)
    {q : Spectator s} (hq : Measurable q) (bq : ∀ p, ‖q p‖ ≤ 1) :
    2 * ‖value s f (pairedFamily s w) q‖ ≤
      ∫ p, ‖q p - q (shiftPoint (twist t) p)‖ ∂variation s f (pairedFamily s w) := by
  have e := difference_bound hs hf (paired_control hw) hq (hq.comp (shift_measurable (twist t)))
    bq (fun _ => bq _)
  have d := signed_value hs fi wj hi hj q
  have e' := congrArg Neg.neg d
  rw [neg_neg] at e'
  rw [← e', sub_neg_eq_add, ← two_mul, norm_mul, Complex.norm_two] at e
  exact e

#print axioms XuGap.SeaFrames.difference_bound
#print axioms XuGap.SeaFrames.twist_cost

end XuGap.SeaFrames
