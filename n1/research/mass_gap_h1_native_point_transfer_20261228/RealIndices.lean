import D4Bridge.RealRead

/-! Fix a label when its actual form is symmetric. Its old partner
then has the same property. Every smear and its action remain unchanged. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι}

theorem real_partner (Z : ContinuumSector J Λ ι) (i : ι) (h : realReading Z i) :
    realReading Z (Z.fields.conjugate i) := by
  intro u v
  rw [Z.fields.adjoint,Z.fields.adjoint,star_star]
  exact (h u v).symm

def measuredDual (Z : ContinuumSector J Λ ι) (i : ι) : ι :=
  if realReading Z i then i else Z.fields.conjugate i

theorem dual_involutive (Z : ContinuumSector J Λ ι) :
    Function.Involutive (measuredDual Z) := by
  intro i
  by_cases h : realReading Z i
  · simp [measuredDual,h]
  have m : ¬realReading Z (Z.fields.conjugate i) := fun e =>
    h (by simpa only [Z.fields.involutive i] using real_partner Z _ e)
  simp only [measuredDual,if_neg h,if_neg m,Z.fields.involutive i]

theorem dual_read (Z : ContinuumSector J Λ ι) (i : ι) (x : Momentum)
    (u v : J.resolution.smooth) :
    (Z.fields.form (measuredDual Z i)).read x u v = star ((Z.fields.form i).read x v u) := by
  unfold measuredDual
  split_ifs with h
  · rw [← Z.translate i x (-x) u v,← Z.translate i x (-x) v u,add_neg_cancel]
    exact h _ _
  exact Z.fields.adjoint i x u v

def measuredFields (Z : ContinuumSector J Λ ι) : ContinuumFields J.resolution ι :=
  { Z.fields with
  conjugate := measuredDual Z
  involutive := dual_involutive Z
  same := by
    intro i
    unfold measuredDual
    split_ifs
    · rfl
    exact Z.fields.same _
  adjoint := dual_read Z }

theorem measured_word (Z : ContinuumSector J Λ ι) (l : List (Z.fields.fields univ)) :
    (measuredFields Z).word l = Z.fields.word l := by
  induction l with
  | nil => rfl
  | cons a _ ih =>
    rw [ContinuumFields.word,ContinuumFields.word,ih]

theorem measured_cyclic (Z : ContinuumSector J Λ ι) : (measuredFields Z).cyclic := by
  have word : (measuredFields Z).word = Z.fields.word := funext (measured_word Z)
  have gen : (measuredFields Z).generated = Z.fields.generated := by
    rw [ContinuumFields.generated,ContinuumFields.generated,word]
  unfold ContinuumFields.cyclic
  rw [gen]
  exact Z.cyclic

def measuredSector (Z : ContinuumSector J Λ ι) : ContinuumSector J Λ ι :=
  { Z with fields := measuredFields Z, cyclic := measured_cyclic Z }

#print axioms XuGap.NativeSchwartz.real_partner
#print axioms XuGap.NativeSchwartz.measuredDual
#print axioms XuGap.NativeSchwartz.dual_involutive
#print axioms XuGap.NativeSchwartz.dual_read
#print axioms XuGap.NativeSchwartz.measuredFields
#print axioms XuGap.NativeSchwartz.measured_word
#print axioms XuGap.NativeSchwartz.measured_cyclic
#print axioms XuGap.NativeSchwartz.measuredSector
end XuGap.NativeSchwartz
