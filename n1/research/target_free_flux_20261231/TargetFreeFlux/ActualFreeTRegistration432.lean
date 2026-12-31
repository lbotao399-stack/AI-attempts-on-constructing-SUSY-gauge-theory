import TargetFreeFlux.ActualFreeTKernel432
import TargetFreeFlux.ActualFreeZRegistration432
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
    (fun x hx=>fun e=>hx (oldCoords_injective (e.trans (by funext i; simp [oldCoords]))))

theorem oldCoords_line (z : E4) (μ : Fin 4) (t : ℝ) :
    oldCoords (line z (μ+1) t)=oldLine (oldCoords z) μ t := by
  funext ν
  simp [oldCoords,line,oldLine,Pi.single_apply]

theorem physicalT_derivative (μ : Fin 4) (x : E4) (hx : x≠0) :
    fderiv ℝ (physicalTKernel μ) x (EuclideanSpace.single (μ+1) 1) =
      partialDeriv μ (fun z=>oldTkernel z μ 3 0 3) (oldCoords x) := by
  have hxn : oldCoords x≠0 := fun e=>hx (oldCoords_injective (e.trans (by funext i; simp [oldCoords])))
  have hf := ((physicalT_smooth μ).contDiffAt
    (isClosed_singleton.isOpen_compl.mem_nhds hx)).differentiableAt (by simp)
  have hx0 : x + (0:ℝ) • EuclideanSpace.single (μ+1) (1:ℝ) = x := by simp
  have hline := ((hasDerivAt_id' (0:ℝ)).smul_const (EuclideanSpace.single (μ+1) (1:ℝ))).const_add x
  have hf' : HasFDerivAt (physicalTKernel μ) (fderiv ℝ (physicalTKernel μ) x)
      (x + (0:ℝ) • EuclideanSpace.single (μ+1) (1:ℝ)) := by
    rw [hx0]; exact hf.hasFDerivAt
  have h := hf'.comp_hasDerivAt 0 hline
  have hder : fderiv ℝ (physicalTKernel μ) x (EuclideanSpace.single (μ+1) 1) =
      deriv (fun t => physicalTKernel μ (line x (μ+1) t)) 0 := by
    simpa only [Function.comp_def, line, one_smul] using h.deriv.symm
  have he := partial_eq_oldLine (oldCoords x) μ
    (((oldTkernel_smooth μ 3 0 3).contDiffAt (nz_open.mem_nhds hxn)).differentiableAt (by simp))
  rw [hder, he]
  simp [physicalTKernel, oldCoords_line]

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
  have ho : oldCoords x≠0 := fun e=>hx (oldCoords_injective (e.trans (by funext i; simp [oldCoords])))
  simp_rw [physicalT_derivative _ _ hx]
  rw [oldTdiv_derivative _ ho,oldTdiv_wick _ ho,oldRadius_physical,oldNormal_physical]
  simp only [Matrix.smul_apply, smul_eq_mul]
  congr 1
  push_cast
  simp only [κ, zpow_neg, zpow_ofNat, inv_pow]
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
  change (∫ X : Fin 2 → E4, freeWordIntegrand (F.base.read 1) (divergenceWord .T μ) X) = _
  apply integral_congr_ae
  filter_upwards [] with X
  have hX : (![X 0,X 1]:Fin 2→E4)=X := by
    funext i; fin_cases i <;> rfl
  simp only [MeasurableEquiv.finTwoArrow_apply]
  unfold freeWordIntegrand freeWordPoint
  change (∏ i : Fin 2, F.base.read 1 ((divergenceWord .T μ).get i).profile (X i)) *
      pointRaw X (fun i : Fin 2 => ((divergenceWord .T μ).get i).label) = _
  have hlab : (fun i : Fin 2 => ((divergenceWord .T μ).get i).label) = ![rawT μ 0, rawT 3 3] := by
    funext i; fin_cases i <;> rfl
  rw [hlab, ←hX, actual_free_T_point]
  simp only [Fin.prod_univ_two, divergenceWord, ActualCalibrationProfiles.read,
    Complex.ofReal_one, one_smul, F.pair_g, F.pair_gp]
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
    F.pair.compact.1.of_isClosed_subset (isClosed_tsupport _) (ordinary_profile_support μ _)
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
  rw [Finset.sum_neg_distrib,←integral_finsetSum]
  · congr 1
    apply integral_congr_ae
    filter_upwards [F.pair.separation.bounds] with x hx
    rw [physicalT_divergence x (point_ne F.pair.separation.hg hx.1)]
    push_cast
    rfl
  · intro μ _
    apply off_origin F.pair.separation
    exact ((physicalT_smooth μ).continuousOn_fderiv_of_isOpen
      isClosed_singleton.isOpen_compl (by simp)).clm_apply continuousOn_const

end
end ChargeCalibration

