import XuGap.BallCenter

/-!
# A common bound for the Hermitian unit ball in scaled units
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {V X : H →L[ℂ] H} {e R : ℝ} {f : ContDiffBump (0:ℝ)}

/-- The given local, translation and spectral data of one observation.
All energies and time motions are in radius-one units. -/
structure BallObservation (R : ℝ) (f : ContDiffBump (0:ℝ)) (e : ℝ)
    (V : H →L[ℂ] H) (Ω : H) (X : H →L[ℂ] H) where
  D : Submodule ℂ H
  G : Superalgebra D
  Γ : Module.End ℂ D
  P : ℝ → H →L[ℂ] H
  cut : EnergyCut (G.P 0) P
  pos : 0 < e
  band : P e = V
  family : BallFamily G Γ f R
  initial : (family.orbit 0).U 0 = X
  U : Momentum → H →L[ℂ] H
  spatial : family.realizes cut pos U ⟪Ω,X Ω⟫_ℂ
  kinematics : BallBand G cut pos U
  translations : VacuumTranslations H
  vacuum : translations.vac = Ω
  pieces : EnergyPieces D H
  field : PointForm pieces
  centered : CenteredBand translations field U
  embed : centered.field.embed = D.subtype
  left : centered.left = cut.core pos.le
  right : centered.right = cut.core pos.le
  forward : BandFlow H 1
  backward : BandFlow H 1
  time : family.time_law P e Ω X forward backward

theorem BallObservation.bound (a : BallObservation R f e V Ω X)
    (u : BallPartition) (hs : 4*1*f.rOut ≤ 1) (hu : e ≤ 1) :
    ‖centeredRead V Ω X‖ ≤ 4*u.cost R f*e := by
  rw [← a.band]
  refine (undo_time_smear f a.forward a.backward hs _).trans ?_
  rw [a.family.average_eq a.spatial a.time]
  have h := (a.family.centered u hu a.spatial a.kinematics a.centered).2
  linarith

omit [CompleteSpace H] in
theorem centeredRead_linear (P : H →L[ℂ] H) (Ω : H) (X Y : H →L[ℂ] H) :
    centeredRead P Ω (X + Complex.I • Y) =
      centeredRead P Ω X + Complex.I • centeredRead P Ω Y := by
  unfold centeredRead
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,inner_add_right,
    inner_smul_right,add_smul,← smul_smul,mul_add,mul_sub,add_mul,sub_mul,
    mul_smul_comm,smul_mul_assoc,smul_sub]
  abel

theorem split_contraction (M : StarSubalgebra ℂ (H →L[ℂ] H)) (h : X ∈ M) (hx : ‖X‖ ≤ 1) :
    ∃ A B : H →L[ℂ] H, A ∈ M ∧ B ∈ M ∧ IsSelfAdjoint A ∧ IsSelfAdjoint B ∧
      ‖A‖ ≤ 1 ∧ ‖B‖ ≤ 1 ∧ X = A + Complex.I • B := by
  have s : star X ∈ M := star_mem h
  refine ⟨realPart X,imaginaryPart X,?_,?_,(realPart X).property,(imaginaryPart X).property,
    (realPart.norm_le X).trans hx,(imaginaryPart.norm_le X).trans hx,
    (realPart_add_I_smul_imaginaryPart X).symm⟩
  · rw [realPart_apply_coe,← Complex.coe_smul]
    exact M.smul_mem (M.add_mem h s) _
  rw [imaginaryPart_apply_coe,← Complex.coe_smul]
  exact M.smul_mem (M.smul_mem (M.sub_mem h s) _) _

#print axioms XuGap.BallObservation.bound
#print axioms XuGap.centeredRead_linear
#print axioms XuGap.split_contraction

end XuGap
