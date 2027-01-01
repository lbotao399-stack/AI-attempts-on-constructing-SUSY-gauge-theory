import ActualFreeTKernel432
import ActualFreeZRegistration432
import ChargeCalibration.SmearedCurrent

/-! Actual physical T divergence calibration: normal Wick current
pair on the same literal raw labels and same physical smears.
Integrates the exact derivative, not a separate fitted free T. -/
namespace ChargeCalibration
open GoT LatticeGap MeasureTheory Set LinearJets.RadialGaussian
open scoped BigOperators ContDiff Matrix
noncomputable section

def physicalTKernel (μ : Fin 4) (z : E4) : ℂ :=
  oldTkernel (oldCoords z) μ 3 0 3

theorem physicalT_smooth (μ : Fin 4) :
    ContDiffOn ℝ ∞ (physicalTKernel μ) {z : E4|z≠0} := by
  unfold physicalTKernel
  exact (oldTkernel_smooth μ 3 0 3).comp oldCoords_smooth.contDiffOn
    (fun x hx=>fun e=>hx (oldCoords_injective (by simpa using e)))

theorem oldCoords_line (z : E4) (μ : Fin 4) (t : ℝ) :
    oldCoords (line z (μ+1) t)=oldLine (oldCoords z) μ t := by
  funext ν
  simp [oldCoords,line,oldLine,Pi.single_apply,EuclideanSpace.single_apply,add_right_inj]

theorem physicalT_derivative (μ : Fin 4) (x : E4) (hx : x≠0) :
    fderiv ℝ (physicalTKernel μ) x (EuclideanSpace.single (μ+1) 1) =
      partial μ (fun z=>oldTkernel z μ 3 0 3) (oldCoords x) := by
  have hxn : oldCoords x≠0 := fun e=>hx (oldCoords_injective (by simpa using e))
  have hf := ((physicalT_smooth μ).contDiffAt
    (isClosed_singleton.isOpen_compl.mem_nhds hx)).differentiableAt (by simp)
  have hline : HasDerivAt (line x (μ+1)) (EuclideanSpace.single (μ+1) 1) 0 := by
    simpa only [line,one_smul,zero_add] using
      (hasDerivAt_const (0:ℝ) x).add
        ((hasDerivAt_id' (0:ℝ)).smul_const (EuclideanSpace.single (μ+1) (1:ℝ)))
  have h := hf.hasFDerivAt.comp_hasDerivAt (f:=line x (μ+1)) 0 hline
  have he := partial_eq_oldLine (oldCoords x) μ
    (((oldTkernel_smooth μ 3 0 3).contDiffAt (nz_open.mem_nhds hxn)).differentiableAt (by simp))
  rw [he,← h.deriv]
  simp [physicalTKernel,oldCoords_line,line]

theorem oldRadius_physical (x : E4) :
    oldRadius (oldCoords x)=‖x‖ := by
  unfold oldRadius
  rw [oldCoords_normSq,Real.sqrt_sq (norm_nonneg _)]

theorem oldNormal_physical (x : E4) :
    oldNormal (oldCoords x)=normal x := by
  funext μ
  simp [oldNormal,oldRadius_physical,normal,oldCoords]

theorem physicalT_divergence (x : E4) (hx : x≠0) :
    (∑ μ : Fin 4,fderiv ℝ (physicalTKernel μ) x
        (EuclideanSpace.single (μ+1) 1)) =
      (((12*(1/Real.pi^2)*(1/Real.pi^2)/‖x‖^8:ℝ):ℂ) • wickCurrent (normal x) 3) 0 3 := by
  have ho : oldCoords x≠0 := fun e=>hx (oldCoords_injective (by simpa using e))
  simp_rw [physicalT_derivative _ _ hx]
  rw [oldTdiv_derivative _ ho,oldTdiv_wick _ ho,oldRadius_physical,oldNormal_physical]
  congr 2
  simp [κ,zpow_neg]
  ring

theorem freeT_word_product (F : ActualFreeCalibration) (μ : Fin 4) :
    freeWordRead (F.base.read 1) (divergenceWord .T μ) =
      ∫ xy : E4×E4, profile [μ] F.pair.g xy.1*F.pair.gp xy.2*
        physicalTKernel μ (xy.1-xy.2) := by
  have h := (volume_preserving_finTwoArrow E4).integral_comp'
    (fun xy : E4×E4=>profile [μ] F.pair.g xy.1*F.pair.gp xy.2*
      physicalTKernel μ (xy.1-xy.2))
  rw [←h]
  unfold freeWordRead
  apply integral_congr_ae
  filter_upwards [] with X
  have hX : (![X 0,X 1]:Fin 2→E4)=X := by
    funext i; fin_cases i <;> rfl
  simp only [Function.comp_apply,MeasurableEquiv.finTwoArrow_apply]
  unfold freeWordIntegrand freeWordPoint
  simp only [divergenceWord,Fin.prod_univ_two,CalibrationSlot.label,CalibrationTag.raw,rawCurrent,
    ActualCalibrationProfiles.read,Complex.ofReal_one,one_smul,F.pair_g,F.pair_gp]
  rw [←hX,actual_free_T_point]
  rfl

theorem freeT_word_derivative (F : ActualFreeCalibration) (μ : Fin 4) :
    freeWordRead (F.base.read 1) (divergenceWord .T μ) =
      -(∫ x, fderiv ℝ (physicalTKernel μ) x (EuclideanSpace.single (μ+1) 1)
          ∂F.pair.separation.law) := by
  let D : E4→ℂ := fun x=>fderiv ℝ (physicalTKernel μ) x (EuclideanSpace.single (μ+1) 1)
  have hDc : ContinuousOn D {z:E4|z≠0} :=
    ((physicalT_smooth μ).continuousOn_fderiv_of_isOpen isClosed_singleton.isOpen_compl
      (by simp)).clm_apply continuousOn_const
  have hD : Integrable D F.pair.separation.law := off_origin F.pair.separation hDc
  have hmeas : Measurable D := measurable_fderiv_apply_const ℝ _ _
  have hs := actual_free_pair_sep F
  have h1 : HasCompactSupport (profile [μ] F.pair.g) :=
    F.pair.compact.1.of_isClosed_subset isClosed_tsupport (ordinary_profile_support μ _)
  have hsep' := hs.mono_left (ordinary_profile_support μ _)
  have hi1 := separated_difference_integrable _ _ h1 F.pair.compact.2 hsep'
    (physicalTKernel μ) (physicalT_smooth μ).continuousOn
  have hi2 := separated_difference_integrable _ _ F.pair.compact.1 F.pair.compact.2 hs D hDc
  rw [freeT_word_product]
  exact derivative_difference_smear F.pair (physicalTKernel μ) hs (physicalT_smooth μ) μ D
    (fun _=>rfl) hmeas hD hi1 hi2

theorem actual_free_T (F : ActualFreeCalibration) : F.readings.T=F.reference.T := by
  change yDivergence (freeWordRead (F.base.read 1)) .T =
    testT F.pair.separation (1/Real.pi^2) (1/Real.pi^2)
  unfold yDivergence testT
  simp_rw [freeT_word_derivative]
  rw [Finset.sum_neg_distrib,←integral_finset_sum]
  · congr 1
    apply integral_congr_ae
    filter_upwards [F.pair.separation.bounds] with x hx
    exact physicalT_divergence x (point_ne F.pair.separation.hg hx.1)
  · intro μ _
    apply off_origin F.pair.separation
    exact ((physicalT_smooth μ).continuousOn_fderiv_of_isOpen
      isClosed_singleton.isOpen_compl (by simp)).clm_apply continuousOn_const

end
end ChargeCalibration

#print axioms ChargeCalibration.actual_free_T
