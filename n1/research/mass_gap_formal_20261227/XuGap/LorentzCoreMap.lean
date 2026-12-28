import XuGap.TurnSite
import XuGap.RotationMix

/-!
# Boosting the common smooth domain and its polynomial products
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Classical
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {S : JointSpectrum H} {e : GapScale} {b c d : ℝ}
  {u v : H} {D Y : ℝ → H →L[ℂ] H}
variable {L : Type} [Group L] [TopologicalSpace L] {A : LorentzAction S L} {g : L} {z : ℂ}

theorem LorentzAction.transform_inv (A : LorentzAction S L) (g : L)
    (x : S.resolution.smooth) : A.transform g (A.transform g⁻¹ x) = x :=
  Subtype.ext (A.motion_inverse g x)

theorem LorentzAction.inv_transform (A : LorentzAction S L) (g : L)
    (x : S.resolution.smooth) : A.transform g⁻¹ (A.transform g x) = x := by
  apply Subtype.ext
  change (A.motion g⁻¹).W ((A.motion g).W x) = _
  rw [← A.product,inv_mul_cancel,A.one]

theorem LorentzAction.transform_inner (A : LorentzAction S L) (g : L)
    (x y : S.resolution.smooth) :
    ⟪A.transform g x,A.transform g y⟫_ℂ = ⟪x,y⟫_ℂ :=
  (A.motion g).W.inner_map_map (x:H) (y:H)

theorem LorentzAction.act_product (A : LorentzAction S L) (g : L)
    (U V : CoreField S.resolution.smooth) :
    (A.symmetry g).map (U.product V) =
      ((A.symmetry g).map U).product ((A.symmetry g).map V) := by
  unfold CoreField.product CoreSymmetry.map
  simp only [CoreSymmetry.multiply]

#print axioms XuGap.LorentzAction.transform_inv
#print axioms XuGap.LorentzAction.inv_transform
#print axioms XuGap.LorentzAction.transform_inner
#print axioms XuGap.LorentzAction.act_product

end XuGap
