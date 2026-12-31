import XuGap.SpinSymbol

/-!
# The line derivatives of the translated projection are physical

The same scaled real charge squares to the generator of the
direction used in the division on each patch.
-/

noncomputable section

open Filter Topology

open scoped InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {S : JointSpectrum H} {E r : ℝ} {f : FourMomentum → ℂ} {v : Momentum}

theorem DirectionSymbol.right (h : DirectionSymbol E v f) (S : JointSpectrum H) :
    S.read f * S.cut E = S.read f := by
  rw [JointSpectrum.cut,← S.mul h.1 (energySymbol_bounded E)]
  apply S.congr (h.1.product (energySymbol_bounded E)) h.1
  intro p hp
  rw [h.2 p hp]
  by_cases ht : p.1 ≤ E <;> simp [energySymbol,ht]

theorem DirectionSymbol.neg (h : DirectionSymbol E v f) :
    DirectionSymbol E (-v) (fun p => (-1:ℂ) * f p) := by
  refine ⟨h.1.scale _,?_⟩
  intro p hp
  dsimp only
  rw [inner_neg_right,Complex.ofReal_neg,h.2 p hp,neg_one_mul,neg_mul]

variable {ι L : Type*} [Group L] [TopologicalSpace L] [CompleteSpace H]
  (X : ContinuumSector S L ι) (he : 0 < E) (hr : 0 < r) (z : ℂ)

end XuGap
