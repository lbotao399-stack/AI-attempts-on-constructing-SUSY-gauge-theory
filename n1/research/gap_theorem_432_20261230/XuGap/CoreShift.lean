import XuGap.AxisMotion

/-!
# Moving core endomorphisms

On smooth vectors translations commute with the time generator,
the real spin charges and grading. An endomorphism of energy order
one varies strongly after evaluation on any fixed smooth vector.
-/

noncomputable section

open MeasureTheory Filter Topology Set

open scoped InnerProductSpace ComplexConjugate

namespace XuGap

variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

variable (y : Momentum)

omit [CompleteSpace H] in
theorem JointSpectrum.translate_norm (S : JointSpectrum H) (v : S.resolution.smooth) :
    ‖S.translate y v‖ = ‖v‖ := S.unitary _ _

def JointSpectrum.moveCore (S : JointSpectrum H) :
    Module.End ℂ S.resolution.smooth where
  toFun := S.translate y
  map_add' _ _ := Subtype.ext (map_add (S.move y) _ _)
  map_smul' z _ := Subtype.ext (map_smul (S.move y) z _)

def JointSpectrum.shiftCore (S : JointSpectrum H) (A : Module.End ℂ S.resolution.smooth) :
    Module.End ℂ S.resolution.smooth := S.moveCore y * A * S.moveCore (-y)

theorem ContinuumSector.shift_spin (z : ℂ) (v : S.resolution.smooth) :
    X.fields.susy.spin z (S.translate y v) = S.translate y (X.fields.susy.spin z v) := by
  simp only [Superalgebra.spin,Superalgebra.spinQ,Superalgebra.spinBar,
    LinearMap.add_apply,LinearMap.smul_apply,X.charge,X.chargeAdj]
  apply Subtype.ext
  simp only [JointSpectrum.translate, Submodule.coe_add,Submodule.coe_smul_of_tower,
    map_add,map_smul]

variable {Q A : Module.End ℂ S.resolution.smooth}

omit [CompleteSpace H] in
theorem JointSpectrum.shift_diff
    (hq : ∀ x u, Q (S.translate x u) = S.translate x (Q u)) (v : S.resolution.smooth) :
    oddDiff Q (S.shiftCore y A) v = S.translate y (oddDiff Q A (S.translate (-y) v)) := by
  rw [oddDiff_apply,oddDiff_apply]
  change Q (S.translate y (A (S.translate (-y) v))) -
    S.translate y (A (S.translate (-y) (Q v))) = _
  rw [hq,hq]
  exact (map_sub (S.moveCore y) _ _).symm

end XuGap
