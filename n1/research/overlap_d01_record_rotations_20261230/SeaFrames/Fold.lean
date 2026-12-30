import SeaFrames.Sign

/-! A measurable section of the circle modulo a half-turn. A single two-valued tag gives a global inverse, including the phase convention at zero. -/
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

def lower (z : ℂ) : Prop := z.re < 0 ∨ (z.re = 0 ∧ z.im < 0)

def bit (z : ℂ) : ℂ := if lower z then -1 else 1

def folded (z : ℂ) : ℂ := bit z * z

theorem bit_meas : Measurable bit := by
  have h : MeasurableSet {z : ℂ | lower z} :=
    (measurableSet_lt Complex.continuous_re.measurable measurable_const).union
      ((measurableSet_eq_fun Complex.continuous_re.measurable measurable_const).inter
        (measurableSet_lt Complex.continuous_im.measurable measurable_const))
  exact Measurable.ite h measurable_const measurable_const

theorem folded_meas : Measurable folded := bit_meas.mul measurable_id

theorem bit_range (z : ℂ) : bit z = -1 ∨ bit z = 1 := by
  unfold bit
  split <;> simp

theorem folded_neg (z : ℂ) : folded (-z) = folded z := by
  by_cases hz : z = 0
  · simp [hz]
  have h : lower (-z) ↔ ¬lower z := by
    have e : z.re ≠ 0 ∨ z.im ≠ 0 := by
      by_contra! h
      exact hz (Complex.ext h.1 h.2)
    simp only [lower, Complex.neg_re, Complex.neg_im]
    constructor <;> intro a
    · intro b
      rcases a with a|⟨a,b'⟩ <;> rcases b with b|⟨b,c⟩ <;> linarith
    · push_neg at a
      by_cases hr : z.re = 0
      · exact Or.inr ⟨neg_eq_zero.mpr hr, neg_neg_of_pos
          (lt_of_le_of_ne (a.2 hr) (e.resolve_left (not_not.mpr hr)).symm)⟩
      · exact Or.inl (neg_neg_of_pos (lt_of_le_of_ne a.1 (Ne.symm hr)))
  unfold folded bit
  rw [if_congr h rfl rfl]
  by_cases e : lower z <;> simp [e]

theorem unfold_bit (z : ℂ) : bit z * folded z = z := by
  rcases bit_range z with h|h <;> simp [folded,h]

theorem folded_phase (z : ℂ) : folded (phase (-z)) = folded (phase z) := by
  by_cases e : z = 0
  · simp [e]
  · simp only [phase, neg_eq_zero, if_neg e, norm_neg, div_neg, folded_neg]

#print axioms XuGap.SeaFrames.lower
#print axioms XuGap.SeaFrames.bit
#print axioms XuGap.SeaFrames.folded
#print axioms XuGap.SeaFrames.bit_meas
#print axioms XuGap.SeaFrames.folded_meas
#print axioms XuGap.SeaFrames.bit_range
#print axioms XuGap.SeaFrames.folded_neg
#print axioms XuGap.SeaFrames.unfold_bit
#print axioms XuGap.SeaFrames.folded_phase

end XuGap.SeaFrames
