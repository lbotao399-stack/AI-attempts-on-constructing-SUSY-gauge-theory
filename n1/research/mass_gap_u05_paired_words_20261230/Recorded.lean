import PairedWords.PairedLaw

/-! Common-history hypotheses at one retained level. The identities are entrywise representations, and only the small local differences are assumed. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter Topology
variable {I X Ω : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable [MeasurableSpace Ω] {ν : Measure Ω} {p q : Ω → ℝ}
variable {M ε : ℝ}
variable {A B : Matrix I I ℂ}

structure RecordPair (A B : Matrix I I ℂ) (M ε : ℝ) (Ω X : Type)
    [MeasurableSpace Ω] [NormedAddCommGroup X] [NormedSpace ℂ X] where
  ν : Measure Ω
  p : Ω → ℝ
  q : Ω → ℝ
  shared : DrawPair ν p q (M * ε)
  F : Ω → X
  G : Ω → X
  leftKet : AEStronglyMeasurable F ν
  rightKet : AEStronglyMeasurable G ν
  kets : ∀ᵐ w ∂ν, Within M (M * ε) (F w) (G w)
  L : I → I → Ω → X →L[ℂ] ℂ
  R : I → I → Ω → X →L[ℂ] ℂ
  leftRow : ∀ i j, AEStronglyMeasurable (L i j) ν
  rightRow : ∀ i j, AEStronglyMeasurable (R i j) ν
  rows : ∀ i j, ∀ᵐ w ∂ν, Within M (M * ε) (L i j w) (R i j w)
  original : ∀ i j, A i j = reading ν p F (L i j)
  paired : ∀ i j, B i j = reading ν q G (R i j)

def Recorded (A B : Matrix I I ℂ) (M ε : ℝ) : Prop :=
  ∃ (Ω X : Type) (_ : MeasurableSpace Ω) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X),
    Nonempty (RecordPair A B M ε Ω X)

theorem Recorded.estimate (h : Recorded A B M ε) (i j : I) :
    Within (M^2) ((M+2)*M^2*ε) (A i j) (B i j) := by
  obtain ⟨Ω,X,_,_,_,⟨g⟩⟩ := h
  rw [g.original,g.paired]
  exact g.shared.compare g.leftKet g.rightKet (g.leftRow i j) (g.rightRow i j) g.kets (g.rows i j)

#print axioms PairedWords.RecordPair
#print axioms PairedWords.Recorded
#print axioms PairedWords.Recorded.estimate

end PairedWords
end
