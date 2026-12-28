import XuGap.LocalOddInterior

/-!
# Boosting localized words at an arbitrary physical separation

D is the origin compression in units of the separation. The target
of the unfiltered covariance law is Y 0, always at unit energy in
these same units. No transfer or vacuum estimate enters this law.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H L ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {X : ContinuumSector S L ι} {e : GapScale} {m : ℕ} {C : ℝ}
    {Y : ℕ → H →L[ℂ] H} {f : ContDiffBump (0:ℝ)}

variable {w : LiftGrowth (S.cut e) Y m C} {j E : ℝ}
    {D : ℝ → H →L[ℂ] H} {g : L} {R : Spatial ≃ₗᵢ[ℝ] Spatial}

def ContinuumSector.localWeight (X : ContinuumSector S L ι) (e : GapScale)
    (D : ℝ → H →L[ℂ] H) (Y : ℕ → H →L[ℂ] H) (g : L) (E j : ℝ) : Prop :=
  ∀ u v : H, ⟪u,D E v⟫_ℂ =
    (↑((Real.exp (Real.log (1/E)*j))⁻¹) : ℂ) *
      ⟪(X.action.motion g).W (S.cut ((e:ℝ)*E) u),
        Y 0 ((X.action.motion g).W (S.cut ((e:ℝ)*E) v))⟫_ℂ

variable (h : X.action.Adapted g E R) (hw : X.localWeight e D Y g E j)
    (he : 0 < E) (hu : E ≤ 1) (a : LocalColumns X w f) (hf : 4*1*f.rOut ≤ 1)

include hw in
theorem ContinuumSector.localWeight.band :
    D E = (↑((Real.exp (Real.log (1/E)*j))⁻¹) : ℂ) •
      compressed ((S.rescale e).cut E) ((X.action.rescale e).pull g (Y 0)) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.smul_apply,inner_smul_right,compressed,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ← ((S.rescale e).cut_band E).hermitian,LorentzAction.pull_pair,S.rescale_cut]
  exact hw u v

include hw he in
theorem ContinuumSector.localWeight.shift (x : Momentum) :
    (S.rescale e).fullShift E x (D E) = (↑((Real.exp (Real.log (1/E)*j))⁻¹) : ℂ) •
      (S.rescale e).fullShift E x ((X.action.rescale e).pull g (Y 0)) := by
  rw [hw.band,map_smul,(S.rescale e).fullShift_apply he.le,
    (S.rescale e).fullShift_apply he.le,(S.rescale e).recompress]

include hw he h in
theorem ContinuumSector.localWeight.strict :
    (X.action.motion g).W ((S.rescale e).interiorCut E (D E X.fields.vacuum)) =
      (↑((Real.exp (Real.log (1/E)*j))⁻¹) : ℂ) •
        ((S.rescale e).spatialAt 1).P (boostedInterior E) (Y 0 X.fields.vacuum) := by
  let T := S.rescale e
  let A := X.action.rescale e
  have k : A.Adapted g E R := h
  change (A.motion g).W (T.interiorCut E (D E X.fields.vacuum)) = _
  rw [hw.band,ContinuousLinearMap.smul_apply,map_smul,map_smul,compressed,
    ContinuousLinearMap.mul_apply,T.cut_ground (S.rescale_ground e X.ground) he.le,
    ← ContinuousLinearMap.mul_apply,← mul_assoc,T.interior_nested,ContinuousLinearMap.mul_apply,
    A.pull_apply,show (A.motion g).W X.fields.vacuum = X.fields.vacuum from X.fixed g,
    ← k.project he,LinearIsometryEquiv.apply_symm_apply]

include hw he h a hf in
theorem LocalColumns.boost :
    Nonempty (OddBoost E j (columnBoxCost C m f)
      (fun x => (S.rescale e).fullShift E x (D E))) := by
  let A := X.action.rescale e
  have k : A.Adapted g E R := h
  obtain ⟨b⟩ := k.wave (D := D E) he
  refine ⟨{
    frame := a.frame hf
    push := A.boostPush g E
    contract := A.boostPush_norm _ _
    mixed := fun x y => (S.rescale e).fullShift E (x + A.unshift g y) (D E)
    base := fun x => by rw [A.unshift_zero,add_zero]
    orbit := b
    cov := ?_
  }⟩
  intro x y
  rw [hw.shift he,← A.boostPush_move g he,S.rescale_transport]
  rfl

#print axioms XuGap.ContinuumSector.localWeight.band
#print axioms XuGap.ContinuumSector.localWeight.shift
#print axioms XuGap.ContinuumSector.localWeight.strict
#print axioms XuGap.LocalColumns.boost

end XuGap
