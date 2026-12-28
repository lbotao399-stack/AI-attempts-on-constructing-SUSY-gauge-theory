import XuGap.RotationSeries
import XuGap.RotationPoint

/-!
# The direct and adjoint columns of a rotated field
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {L : Type} [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {A : LorentzAction S L} {E j : ℝ} {R : Spatial ≃ₗᵢ[ℝ] Spatial} {g : L}
variable {ι : Type} [CompleteSpace H] {X : ContinuumSector S L ι} {i k : ι}
    (hr : X.action.momentum g = spatialTurn R) (e : GapScale) (f : TimeTest)

variable (c : ι → ℂ) (b : ι → ι)
include hr in
theorem ContinuumSector.turn_expansion (a : ι)
    (h : ∀ E, (X.action.motion g).W
      (originOp (X.fields.form a) E X.fields.vacuum) =
        ∑ k ∈ (X.mix g i).support, c k • originOp (X.fields.form (b k)) E X.fields.vacuum) :
    (X.action.motion g).W (X.oddColumn e a f X.fields.vacuum) =
      ∑ k ∈ (X.mix g i).support, c k • X.oddColumn e (b k) f X.fields.vacuum := by
  refine (S.oddCuts X.ground e).rotate_column (i := a) f
    (fun k => sliceOrigin_growth S e (X.fields.form k))
    (X.action.motion g).W.toContinuousLinearEquiv.toContinuousLinearMap
    (X.mix g i).support c b (ContinuumSector.turn_clock hr e) (ContinuumSector.turn_band hr e) ?_
  intro n
  change (X.action.motion g).W (sliceOrigin _ _ _ _) = _
  simp only [sliceOrigin,fifth,ContinuousLinearMap.smul_apply,map_smul,h,Finset.smul_sum]
  exact Finset.sum_congr rfl (fun k _ => smul_comm _ _ _)

include hr in
theorem ContinuumSector.turn_column (i : ι) :
    (X.action.motion g).W (X.oddColumn e i f X.fields.vacuum) =
      ∑ k ∈ (X.mix g i).support, X.mix g i k • X.oddColumn e k f X.fields.vacuum := by
  apply ContinuumSector.turn_expansion (i := i) hr e f (X.mix g i) id i
  intro E
  rw [ContinuumSector.turn_origin hr,X.fixed]
  rfl

include hr in
theorem ContinuumSector.turn_conjugate (i : ι) :
    (X.action.motion g).W (X.oddColumn e (X.fields.conjugate i) f X.fields.vacuum) =
      ∑ k ∈ (X.mix g i).support, conj (X.mix g i k) •
        X.oddColumn e (X.fields.conjugate k) f X.fields.vacuum := by
  apply ContinuumSector.turn_expansion (i := i) hr e f
    (fun k => conj (X.mix g i k)) X.fields.conjugate (X.fields.conjugate i)
  intro E
  rw [ContinuumSector.turn_adjoint hr,X.fixed]

#print axioms XuGap.ContinuumSector.turn_expansion
#print axioms XuGap.ContinuumSector.turn_column
#print axioms XuGap.ContinuumSector.turn_conjugate

end XuGap
