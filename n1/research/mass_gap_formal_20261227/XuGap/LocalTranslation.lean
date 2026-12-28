import XuGap.CoreSymmetry
import XuGap.TranslationUnitary

/-!
# Translations of paired local readings
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)


def JointSpectrum.shiftSymmetry (S : JointSpectrum H) (x : Momentum) :
    CoreSymmetry S.resolution.smooth where
  U := S.motionEquiv x
  V := {
    toFun := S.translate x
    invFun := S.translate (-x)
    map_add' := fun u v => Subtype.ext (map_add (S.move x) _ _)
    map_smul' := fun z u => Subtype.ext (map_smul (S.move x) z _)
    left_inv := S.translate_back x
    right_inv := fun u => by simpa using S.translate_back (-x) u
  }
  agree _ := rfl

theorem ContinuumSector.carries_shift (x : Momentum) (O : Set Momentum) :
    Carries (S.shiftSymmetry x) X.fields O (translated x O) := by
  intro i f hf hs
  obtain ⟨u,hu,ht,he⟩ := translated_test x f hf
  have h : (S.shiftSymmetry x).V.conj (X.fields.smear i f).act = (X.fields.smear i u).act := by
    apply LinearMap.ext
    intro y
    obtain ⟨v,rfl⟩ := (S.shiftSymmetry x).V.surjective y
    rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
    exact (X.smear_shift x i f u hf hu he v).symm
  rw [h]
  exact .basic _ _ hu (fun y hy => hs (ht hy))

theorem ContinuumSector.local_move {O : Set Momentum} {p : Bool} {u v : H}
    (h : LocalVector X.fields O p X.fields.vacuum u v) (x : Momentum) :
    LocalVector X.fields (translated x O) p X.fields.vacuum (S.move x u) (S.move x v) := by
  have he : (S.shiftSymmetry x).V X.fields.vacuum = X.fields.vacuum :=
    Subtype.ext (S.fixed_of_ground X.ground _)
  have ha := (X.carries_shift x O).vector h
  rwa [he] at ha

theorem ContinuumSector.local_column {e : GapScale} {r : ℝ} {p : Bool} {u v : H}
    (h : LocalVector X.fields (columnBall e r 0) p X.fields.vacuum u v)
    (y : Spatial) :
    LocalVector X.fields (columnBall e r y) p X.fields.vacuum
      ((S.rescale e).spatialSpec.U y u) ((S.rescale e).spatialSpec.U y v) := by
  rw [S.spatial_rescale]
  have hO : translated ((e:ℝ)⁻¹ • spaceVector y) (columnBall e r 0) = columnBall e r y := by
    ext z
    simp [translated,columnBall,Metric.mem_closedBall,dist_eq_norm]
  rw [← hO]
  exact X.local_move h _

#print axioms XuGap.ContinuumSector.carries_shift
#print axioms XuGap.ContinuumSector.local_move
#print axioms XuGap.ContinuumSector.local_column

end XuGap
