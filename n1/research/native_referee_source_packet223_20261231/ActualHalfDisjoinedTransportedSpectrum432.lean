import ActualHalfDisjoinedOldSpectrumBinding432
import ActualPrePointResidualAlgebra432

/-! Transport the already constructed actual old lower physical
Poincare representation along the SAME onto broad-word isometry.
Exact joint spectrum and every spectral smear on the broad carrier
are the old ones conjugated; the physical completed heat/spatial
motions equal its positive residual factors. No new spectrum. -/
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper GoT GoT.Theory Complex MeasureTheory Filter TargetReconstruction.Periodic
open scoped Topology ContDiff InnerProductSpace BigOperators
noncomputable section
variable {H1 H2 : Type}
  [NormedAddCommGroup H1] [InnerProductSpace ℂ H1] [CompleteSpace H1]
  [NormedAddCommGroup H2] [InnerProductSpace ℂ H2] [CompleteSpace H2]

def actualBroadConjugateIso (J : H1≃ₗᵢ[ℂ] H2) (A : H1≃ₗᵢ[ℂ] H1) :
    H2≃ₗᵢ[ℂ] H2 := (J.symm.trans A).trans J

theorem actualBroadConjugateIso_apply (J : H1≃ₗᵢ[ℂ] H2) (A : H1≃ₗᵢ[ℂ] H1)
    (x : H2) : actualBroadConjugateIso J A x=J (A (J.symm x)) := rfl

def actualBroadPoincareRep (J : H1≃ₗᵢ[ℂ] H2) (P : PoincareRep H1) :
    PoincareRep H2 where
  trans a:=actualBroadConjugateIso J (P.trans a)
  trans_add a b v:=by simp [actualBroadConjugateIso_apply,P.trans_add]
  trans_continuous v:=J.continuous.comp (P.trans_continuous (J.symm v))
  lor :=
    { toFun := fun A=>actualBroadConjugateIso J (P.lor A)
      map_one' := by ext v; simp [actualBroadConjugateIso_apply]
      map_mul' A B := by ext v; simp [actualBroadConjugateIso_apply] }
  lor_continuous v:=J.continuous.comp (P.lor_continuous (J.symm v))
  covariant A a v:=by simp [actualBroadConjugateIso_apply,P.covariant]

theorem actualBroadPoincareSpectrum (J : H1≃ₗᵢ[ℂ] H2)
    (P : PoincareRep H1) (sp : P.SpectrumIn forwardCone) :
    (actualBroadPoincareRep J P).SpectrumIn forwardCone := by
  intro f hf v
  obtain ⟨x,rfl⟩ := J.surjective v
  calc
    _ = ∫ a : E4,J (f a • P.trans a x) := by
      apply integral_congr_ae
      filter_upwards [] with a
      simp [actualBroadPoincareRep,actualBroadConjugateIso_apply]
    _ = J (∫ a : E4,f a • P.trans a x) := J.toLinearIsometry.integral_comp_comm _
    _ = 0 := by rw [sp f hf x,map_zero]

/-- All spectral smears, not just heat at one t. -/
theorem actualBroadPoincareSmear (J : H1≃ₗᵢ[ℂ] H2)
    (P : PoincareRep H1) (f : GoT.Test) :
    Band.smear (actualBroadPoincareRep J P) f=
      actualConjugateRow J (Band.smear P f) := by
  ext v
  rw [actualConjugateRow_apply,Band.smear_apply,Band.smear_apply]
  rw [←J.toLinearIsometry.integral_comp_comm]
  apply integral_congr_ae
  filter_upwards [] with a
  simp [actualBroadPoincareRep,actualBroadConjugateIso_apply,map_smul]

/-- Fixed old positive-residual test: translating the smeared
heat by a is literally the spatial translation composed with the
heat factor. This uses the original actual Band.trans_smear. -/
theorem actualOldResidualFactor (P : PoincareRep H1) (κ : ℝ→GoT.Test)
    (ε : ℝ) (a : E4) :
    Spectral.actualResidualOperator P κ [] (ε,a)=
      (P.trans a).toContinuousLinearEquiv.toContinuousLinearMap *
        Spectral.actualResidualOperator P κ [] (ε,0) := by
  ext x
  have hz : SchwartzMap.compSubConstCLM ℂ (0:E4) (κ ε)=κ ε := by
    ext1 y
    simp [SchwartzMap.compSubConstCLM_apply]
  change Band.smear P (SchwartzMap.compSubConstCLM ℂ a (κ ε)) x=
    P.trans a (Band.smear P (SchwartzMap.compSubConstCLM ℂ (0:E4) (κ ε)) x)
  rw [hz,Band.trans_smear]
  rfl

def actualSpatialIndexOfOld (a : E4) (ha : a 0=0) : actualSpatialSub :=
  ⟨TargetReconstruction.Donor.pointEquiv a,by
      rw [TargetReconstruction.Donor.pointEquiv_time,ha,neg_zero]⟩

/-- The residual rows used by the existing sharp-time/point
construction are EXACTLY the actual completed broad positive
heat and spatial motion from the selected W. -/
theorem actualBroadResidualRead
    (J : H1≃ₗᵢ[ℂ] H2) (P : PoincareRep H1) (κ : ℝ→GoT.Test)
    (T : ℝ≥0→BoundedRow H2) (U : actualSpatialSub→BoundedRow H2)
    (hT : ∀ t : ℝ≥0,0<t→T t=actualConjugateRow J
      (Spectral.actualResidualOperator P κ [] ((t:ℝ),0)))
    (hU : ∀ a : actualSpatialSub,U a=actualConjugateRow J
      (P.trans (TargetReconstruction.Donor.pointEquiv.symm a.val)).toContinuousLinearEquiv.toContinuousLinearMap)
    (ε : ℝ) (he : 0<ε) (a : E4) (ha : a 0=0) :
    actualConjugateRow J (Spectral.actualResidualOperator P κ [] (ε,a))=
      U (actualSpatialIndexOfOld a ha) * T ⟨ε,he.le⟩ := by
  rw [actualOldResidualFactor,actualConjugateRow_mul,hU,hT _ (by exact he)]
  change actualConjugateRow J (P.trans a).toContinuousLinearEquiv.toContinuousLinearMap *
    actualConjugateRow J (Spectral.actualResidualOperator P κ [] (ε,0))=
    actualConjugateRow J (P.trans (TargetReconstruction.Donor.pointEquiv.symm
      (TargetReconstruction.Donor.pointEquiv a))).toContinuousLinearEquiv.toContinuousLinearMap *
      actualConjugateRow J (Spectral.actualResidualOperator P κ [] (ε,0))
  rw [TargetReconstruction.Donor.pointEquiv.symm_apply_apply]

/-- Same old cone moment derivatives on the transported broad
carrier, through the existing residual smoothness theorem. -/
theorem actualBroadResidualSmooth
    (J : H1≃ₗᵢ[ℂ] H2) (P : PoincareRep H1) (sp : P.SpectrumIn forwardCone)
    {κ : ℝ→GoT.Test} (hκ : Recon.IsHeat κ) (l : List (Fin 4)) :
    ContDiffOn ℝ ∞ (fun z=>Spectral.actualResidualOperator (actualBroadPoincareRep J P) κ l z)
      {z : ℝ×E4 | 0<z.1} := by
  have h := actualConjugateResidualSmooth J P sp hκ l
  apply h.congr
  intro z hz
  exact actualBroadPoincareSmear J P (Spectral.actualResidualMomentTest κ l z.1 z.2)

/-- Smooth translation domain on the broad physical Hilbert space
is precisely the transported old one; energy derivatives use this
same graph core, not an auxiliary domain. -/
theorem actualBroadSmoothIff (J : H1≃ₗᵢ[ℂ] H2) (P : PoincareRep H1) (x : H1) :
    J x∈(actualBroadPoincareRep J P).smooth↔x∈P.smooth := by
  change ContDiff ℝ ∞ (fun a=> (actualBroadPoincareRep J P).trans a (J x))↔
    ContDiff ℝ ∞ (fun a=>P.trans a x)
  have he : (fun a=> (actualBroadPoincareRep J P).trans a (J x))=
      (fun a=>J (P.trans a x)) := by
    funext a
    simp [actualBroadPoincareRep,actualBroadConjugateIso_apply]
  rw [he]
  constructor
  · intro h
    have h' := (J.symm.toContinuousLinearEquiv.restrictScalars ℝ).contDiff.comp h
    simpa only [Function.comp_def,LinearIsometryEquiv.symm_apply_apply] using h'
  · intro h
    exact (J.toContinuousLinearEquiv.restrictScalars ℝ).contDiff.comp h

end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualBroadPoincareSpectrum
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualBroadPoincareSmear
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualBroadResidualRead
