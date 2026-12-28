import XuGap.ActualD01AllRankHeightEdge
import XuGap.ActualD01SourceOrderPhase
namespace XuGap.ActualD01SourceOrderHeightEdge
noncomputable section
open scoped Matrix
open ActualFiniteSU2OverlapU01 ActualD01AllRankHeightEdge ActualD01SourceOrderPhase
open ActualD01SpectralProjection XuGap.OriginalMeasure.Occupied
variable {n:ℕ} [NeZero n]
/-- Literal original left-source phase, not a refitted centered normalization. -/
theorem literal_left_source_phase (U:Config n) (m:ℝ) (k:ℕ) (rows:Fin k → Slot n → ℂ):
    leftSourceCoefficient U m k rows=sourcePhase k*fieldWord U m k rows:=rfl
/-- Native exterior bras have the reversed field-list order. The true left-source
phase relative to the field word is sourcePhase k. This identity applies the
two-slot phase change to the exact singular-safe centered height deletion;
the original centered-source/auxiliary identity is the existing U02 datum. -/
theorem centered_height_source_phase_deletion (β:ℝ) (U:Config n) (ha:gaugeDensity β U≠0)
    (c:ℝ) (hc:0<c) (h l:Test (Slot n)) (xs:List (Test (Slot n))):
    sourcePhase (xs.length+2)*
      original U (centered charge (h ᵥ*heightProjection U c) (centeredList (l::xs)))=
        sourcePhase xs.length*original U (edgeDeletedList (heightRemoval U c h) (l::xs)) := by
  rw [source_phase_add_two,original_height_word_deletion β U ha c hc h (l::xs),neg_mul,mul_neg,neg_neg]
#print axioms literal_left_source_phase
#print axioms centered_height_source_phase_deletion
end
end XuGap.ActualD01SourceOrderHeightEdge
