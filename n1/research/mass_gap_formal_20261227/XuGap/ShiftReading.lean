import XuGap.CoreShift

/-!
# Covariant families of smooth measurements

The order-one estimate on the first variation suffices here,
since its argument varies continuously in the energy graph norm.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

variable {r K : ℝ} (A : LocalReading X.fields.susy X.fields.grade r K)

theorem ContinuumSector.shift_grade (x : Momentum) (v : S.resolution.smooth) :
    X.fields.grade.core (S.translate x v) = S.translate x (X.fields.grade.core v) :=
  Subtype.ext (congrArg (fun B : H →L[ℂ] H => B v) (X.grading (splitPosition x)).eq)

def ContinuumSector.readAt (x : Momentum) :
    LocalReading X.fields.susy X.fields.grade r K where
  op := S.transport x A.op
  act := S.shiftCore x A.act
  agrees v := congrArg (S.move x) (A.agrees (S.translate (-x) v))
  symmetric u v := by
    have ht (y : Momentum) (a b : S.resolution.smooth) :
        ⟪S.translate y a,b⟫_ℂ = ⟪a,S.translate (-y) b⟫_ℂ := S.move_inner _ _ _
    change ⟪S.translate x (A.act (S.translate (-x) u)),v⟫_ℂ =
      ⟪u,S.translate x (A.act (S.translate (-x) v))⟫_ℂ
    rw [ht,A.symmetric,ht,neg_neg]
  even := by
    apply LinearMap.ext
    intro v
    change S.translate x (A.act (S.translate (-x) (X.fields.grade.core v))) =
      X.fields.grade.core (S.translate x (A.act (S.translate (-x) v)))
    rw [X.shift_grade,← X.shift_grade]
    exact congrArg (S.translate x) (LinearMap.congr_fun A.even.eq _)
  contract v := by
    change ‖S.translate x (A.act (S.translate (-x) v))‖ ≤ ‖v‖
    rw [S.translate_norm]
    simpa only [S.translate_norm] using A.contract (S.translate (-x) v)
  derivative v := by
    rw [JointSpectrum.shift_diff _ (X.momentum_shift 0),S.translate_norm]
    simpa only [S.translate_norm] using A.derivative (S.translate (-x) v)
  smooth := X.shift_bounded x A.smooth

theorem ContinuumSector.variation_cont (z : ℂ) (v : S.resolution.smooth) :
    Continuous (fun x => (oddDiff (X.fields.susy.spin z) (X.readAt A x).act v : H)) := by
  have h := A.smooth.diff_order X.fields.susy.up (X.fields.susy.spin_order z) 0
  rw [A.smooth.base] at h
  change Continuous (fun x => (oddDiff (X.fields.susy.spin z) (S.shiftCore x A.act) v : H))
  simp_rw [JointSpectrum.shift_diff _ (fun x => X.shift_spin x z)]
  exact S.move_cont continuous_id ((X.order_cont h v).comp continuous_neg)

#print axioms XuGap.ContinuumSector.shift_grade
#print axioms XuGap.ContinuumSector.variation_cont

end XuGap
