import XuGap.TimeProduct

/-!
# A compactly regularized separated product at every scale

Use the original one-field time smears. The hypothesis on each
regularized field is single-field covariance under smearing together
with the usual separated-field inputs at reduced spacelike margin.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

def timeBump (b : ContDiffBump (0:ℝ)) : TimeTest :=
  compactTime (f := fun t => (b.normed volume t : ℂ))
    (Complex.ofRealCLM.contDiff.comp (b.contDiff_normed (n := ⊤)))
    (b.hasCompactSupport_normed.comp_left (g := Complex.ofReal) (by simp))

variable {D H P : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {E : P → EnergyPieces D H} {A B F : P → ℝ → Module.End ℂ D}

variable {ι : Type*} {m : ℕ} {C : ℝ} {b : ContDiffBump (0 : ℝ)}
    (S : ∀ w, SeparatedFields ι (E w) m C b) (hc : 0 ≤ C)

end XuGap
