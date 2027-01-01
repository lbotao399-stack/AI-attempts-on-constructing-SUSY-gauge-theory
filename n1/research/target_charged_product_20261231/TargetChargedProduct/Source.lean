import TargetChargedProduct.Sequence
import TargetChargedProduct.Schedule
import TargetShortDistance.Recover

/-! The ordered inverse column supplies the same Running instance used by Step 22. -/

namespace TargetReconstruction.ShortTest.Charged
open MeasureTheory Filter Paper
open scoped Topology ComplexConjugate
noncomputable section

structure Selection (S : Schedule) where
  q : ℕ → ℕ
  tends : Tendsto q atTop atTop
  E : ℕ → Plane
  small : ∃ B D K : ℝ, 0 ≤ K ∧
    (∀ᶠ n in atTop, ((S.h (q n))^2)⁻¹ ≤ K * Real.exp (D * (delay S.s S.x (q n))^3)) ∧
    ∀ᶠ n in atTop, ∀ i j, ‖E (q n) i j - (S.h (q n) : ℂ)^2 * (1 : Plane) i j‖ ≤
      B * Real.exp (-2 * (delay S.s S.x (q n))^4)

variable {S : Schedule} (Y : Selection S)

def Selection.scales : Scales := chosen S.s Y.tends

def Selection.matrix : ℕ → Plane :=
  coordinates S.s.r S.h S.β S.M Y.E ∘ Y.q

def Selection.physicalMap : ℕ → Plane :=
  reading S.s.r S.M Y.E ∘ Y.q

theorem Selection.invertible_limit :
    ∃ F : Plane, F.det ≠ 0 ∧ Tendsto Y.matrix atTop (𝓝 F) := by
  obtain ⟨_,_,_,hk,w,e⟩ := Y.small
  exact readout_limit S.s.pos S.h_pos S.limiting Y.tends
    (end_error Y.tends S.h_pos hk w e)

def Selection.run : Running Y.scales where
  β := S.β ∘ Y.q
  C := Y.matrix
  endC := Y.invertible_limit.choose
  asymptotic := S.asymptotic.comp Y.tends
  converges := Y.invertible_limit.choose_spec.2
  invertible := Y.invertible_limit.choose_spec.1

theorem Selection.entry (n : ℕ) (i k : Fin 2) :
    block Y.run n i k = Y.physicalMap n i k := by
  have e := literal_reading S.s.pos S.h_pos S.beta_pos (raw_regular S.regular) Y.E (Y.q n)
  exact (congrArg (fun X : Plane => X i k) e).symm

#print axioms TargetReconstruction.ShortTest.Charged.Selection.entry
#print axioms TargetReconstruction.ShortTest.Charged.Selection.run

end
end TargetReconstruction.ShortTest.Charged
