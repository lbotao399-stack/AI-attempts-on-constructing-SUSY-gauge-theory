import XuGap.BoostPull
import XuGap.OddPointBox

/-!
# Recovering the compressed boost law from a point multiplet weight
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {L : Type} [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {A : LorentzAction S L} {E j : ℝ} {R : Spatial ≃ₗᵢ[ℝ] Spatial} {g : L}
variable {ι : Type} [CompleteSpace H] {X : ContinuumSector S L ι} {i k : ι}

/-- The boost weight is an identity on the Lorentz matrix of field labels
at the origin. Both test vectors are arbitrary smooth vectors. -/
def ContinuumSector.BoostWeight (X : ContinuumSector S L ι) (g : L) (E j : ℝ) (i k : ι) : Prop :=
  ∀ u v : S.resolution.smooth, (X.mix g i).sum (fun a c => c * (X.fields.form a).read 0 u v) =
    (↑((Real.exp (Real.log (1/E)*j))⁻¹) : ℂ) * (X.fields.form k).read 0 u v

variable (h : X.action.Adapted g E R) (hw : X.BoostWeight g E j i k)
    (he : 0 < E) (hu : E ≤ 1)

include h he hu in
theorem LorentzAction.Adapted.input (v : H) :
    X.action.transform g ((S.input E).includeBand v) =
      (S.input 1).includeBand ((X.action.motion g).W (S.cut E v)) :=
  Subtype.ext (h.bounded he hu v).symm

include h hw he hu in
theorem ContinuumSector.BoostWeight.band :
    originOp (X.fields.form i) E = (↑((Real.exp (Real.log (1/E)*j))⁻¹) : ℂ) •
      compressed (S.cut E) (X.action.pull g (originOp (X.fields.form k) 1)) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [originOp,physicalPoint_element,X.transform,map_zero,hw,h.input he hu,h.input he hu,
    ContinuousLinearMap.smul_apply,inner_smul_right,compressed,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ← (S.cut_band E).hermitian,X.action.pull_pair,originOp,physicalPoint_element]

include h hw he hu in
theorem ContinuumSector.BoostWeight.shift (x : Momentum) :
    S.fullShift E x (originOp (X.fields.form i) E) =
      (↑((Real.exp (Real.log (1/E)*j))⁻¹) : ℂ) •
      S.fullShift E x (X.action.pull g (originOp (X.fields.form k) 1)) := by
  rw [hw.band h he hu,map_smul,S.fullShift_apply he.le,S.fullShift_apply he.le,S.recompress]

include h hw he hu in
theorem ContinuumSector.BoostWeight.spatial (x : Momentum) (y : Spatial) :
    S.fullShift E (x + X.action.unshift g y) (originOp (X.fields.form i) E) =
      (↑((Real.exp (Real.log (1/E)*j))⁻¹) : ℂ) •
      X.action.boostPush g E x (X.oddPoint unitScale k y) := by
  rw [hw.shift h he hu,X.odd_unit,X.action.boostPush_move g he]

#print axioms XuGap.LorentzAction.Adapted.input
#print axioms XuGap.ContinuumSector.BoostWeight.band
#print axioms XuGap.ContinuumSector.BoostWeight.shift
#print axioms XuGap.ContinuumSector.BoostWeight.spatial

end XuGap
