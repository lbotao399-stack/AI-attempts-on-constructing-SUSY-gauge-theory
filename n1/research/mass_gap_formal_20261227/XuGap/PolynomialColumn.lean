import XuGap.ColumnSupport
import XuGap.ColumnIdentity

/-!
# Simultaneous approximation of short time averages of field polynomials
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} (A : CoreField S.resolution.smooth)

variable (e : GapScale) {m : ℕ} {C : ℝ} {Ω : H} (hg : S.cut 0 Ω = Ω)
    (h : SliceGrowth (A.corner e) m C) (b : ContDiffBump (0:ℝ))

theorem CoreField.column_adjoint (y : Spatial) (v : H) :
    S.timeColumn e hg h.star (timeBump b) y v =
      ∫ t, b.normed volume t • A.reverse.movingColumn e y v t := by
  have h' : SliceGrowth (A.reverse.corner e) m C := A.corner_star e ▸ h.star
  have he {D F : ℝ → H →L[ℂ] H} (heq : D = F) (ha : SliceGrowth D m C)
      (hb : SliceGrowth F m C) :
      S.timeColumn e hg ha (timeBump b) = S.timeColumn e hg hb (timeBump b) := by
    subst F
    rfl
  rw [he (A.corner_star e) h.star h',A.reverse.column_eq e y v hg h']

variable {ι L : Type} [Group L] [TopologicalSpace L] (X : ContinuumSector S L ι)

theorem ContinuumSector.polynomial_column {p : Bool} {r R : ℝ}
    (hr : r+b.rOut ≤ R) (ha : LocalCorePair X.fields (columnBall e r 0) p A) :
    SliceLocalized S e hg h X.fields R p (timeBump b) := by
  intro y v
  rw [A.column_eq e y v hg h,A.column_adjoint e hg h]
  exact LocalVector.integral (X.column_reading e b hr ha y v)
    (b.continuous_normed.smul (A.moving_cont e y v))
    (b.continuous_normed.smul (A.reverse.moving_cont e y v))
    b.hasCompactSupport_normed.smul_right b.hasCompactSupport_normed.smul_right

#print axioms XuGap.CoreField.column_adjoint
#print axioms XuGap.ContinuumSector.polynomial_column

end XuGap
