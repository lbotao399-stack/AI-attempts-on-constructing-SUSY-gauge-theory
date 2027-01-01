import ActualFreeWickKernelBind432
import ActualFreeSeparatedIBP432
import ChargeCalibration.SmearedPair
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Native actual Z source: fixed physical bilinear labels, literal
old covariance and compact disjoint smear. The result binds the
actual free reference word to the collaborator's testZ, rather than
receiving an arbitrary free Z amplitude. Source replay pending. -/
namespace ChargeCalibration
open GoT LatticeGap MeasureTheory Set
open LinearJets.RadialGaussian
open XuGap.ActualFiniteSU2OverlapU01
open scoped ContDiff BigOperators Matrix
noncomputable section

def physicalPairKernel (z : E4) : ℂ :=
  bilinearPair (crossPair (1/Real.pi^2) z)

theorem physicalPairKernel_smooth :
    ContDiffOn ℝ ∞ physicalPairKernel {z : E4 | z≠0} := by
  simp_rw [physicalPairKernel,wick_radial,radial]
  have h2 : ContDiff ℝ ∞ (fun z : E4 => ‖z‖^2) :=
    contDiff_norm_sq ℝ
  have h6 : ContDiff ℝ ∞ (fun z : E4 => ‖z‖^6) := by
    simpa only [←pow_mul,show 2*3=6 by decide] using h2.pow 3
  have hi := h6.contDiffOn.inv (fun z hz=>pow_ne_zero _ (norm_ne_zero_iff.mpr hz))
  exact contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hi)

theorem physicalPairDerivative_line (z : E4) (hz : z≠0) (ν : Fin 4) :
    fderiv ℝ physicalPairKernel z (EuclideanSpace.single ν 1) =
      deriv (fun t => physicalPairKernel (line z ν t)) 0 := by
  have h := (physicalPairKernel_smooth.contDiffAt
    (isClosed_singleton.isOpen_compl.mem_nhds hz)).differentiableAt (by simp)
  have hl : HasDerivAt (line z ν) (EuclideanSpace.single ν 1) 0 := by
    simpa only [line,one_smul,zero_add] using
      (hasDerivAt_const (0:ℝ) z).add
        ((hasDerivAt_id' (0:ℝ)).smul_const (EuclideanSpace.single ν (1:ℝ)))
  have he := h.hasFDerivAt.comp_hasDerivAt (f:=line z ν) 0 hl
  simpa [line] using he.deriv.symm

/-- Literal product word smear. The volume equivalence sends
the Fin2 tuple to its ordered pair and preserves measure. -/
theorem freeZ_word_product (F : ActualFreeCalibration) (μ : Fin 4) :
    freeWordRead (F.base.read 1) (zWord μ) =
      ∫ xy : E4×E4, profile [μ] F.pair.g xy.1*F.pair.gp xy.2*
        physicalPairKernel (xy.1-xy.2) := by
  have h := (volume_preserving_finTwoArrow E4).integral_comp'
    (fun xy : E4×E4 => profile [μ] F.pair.g xy.1*F.pair.gp xy.2*
      physicalPairKernel (xy.1-xy.2))
  rw [← h]
  unfold freeWordRead
  apply integral_congr_ae
  filter_upwards [] with X
  have hX : (![X 0,X 1]:Fin 2→E4)=X := by
    funext i
    fin_cases i <;> rfl
  simp only [Function.comp_apply,MeasurableEquiv.finTwoArrow_apply]
  unfold freeWordIntegrand freeWordPoint
  simp only [zWord,Fin.prod_univ_two,CalibrationSlot.label,CalibrationTag.raw,
    ActualCalibrationProfiles.read,Complex.ofReal_one,one_smul,F.pair_g,F.pair_gp]
  rw [← hX,actual_free_B12_point]
  rfl

theorem actual_free_pair_sep (F : ActualFreeCalibration) :
    Disjoint (tsupport F.pair.g) (tsupport F.pair.gp) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have h := (F.pair.bounds x hx x hy).1
  simp at h
  exact (not_lt_of_ge h) F.pair.gap_pos

theorem freeZ_word_difference (F : ActualFreeCalibration) (μ : Fin 4) :
    freeWordRead (F.base.read 1) (zWord μ) =
      -(∫ x, deriv (fun t=>physicalPairKernel (line x (μ+1) t)) 0 ∂F.pair.separation.law) := by
  let D : E4→ℂ := fun x=>fderiv ℝ physicalPairKernel x (EuclideanSpace.single (μ+1) 1)
  have hDc : ContinuousOn D {z:E4|z≠0} :=
    (physicalPairKernel_smooth.continuousOn_fderiv_of_isOpen
      isClosed_singleton.isOpen_compl (by simp)).clm_apply continuousOn_const
  have hD : Integrable D F.pair.separation.law := off_origin F.pair.separation hDc
  have hmeas : Measurable D := measurable_fderiv_apply_const ℝ _ _
  have hs := actual_free_pair_sep F
  have h1 : HasCompactSupport (profile [μ] F.pair.g) :=
    F.pair.compact.1.of_isClosed_subset isClosed_tsupport (ordinary_profile_support μ _)
  have hsep' := hs.mono_left (ordinary_profile_support μ _)
  have hi1 := separated_difference_integrable _ _ h1 F.pair.compact.2 hsep'
    physicalPairKernel physicalPairKernel_smooth.continuousOn
  have hi2 := separated_difference_integrable _ _ F.pair.compact.1 F.pair.compact.2 hs D hDc
  rw [freeZ_word_product]
  rw [derivative_difference_smear F.pair physicalPairKernel hs physicalPairKernel_smooth μ D
    (fun _=>rfl) hmeas hD hi1 hi2]
  congr 1
  apply integral_congr_ae
  filter_upwards [F.pair.separation.bounds] with x hx
  exact physicalPairDerivative_line x (point_ne F.pair.separation.hg hx.1) (μ+1)

/-- Finally the actual derivative-in-first-test Z read agrees with
literal testZ, including the API's minus and cyclic time axis. -/
theorem actual_free_Z (F : ActualFreeCalibration) : F.readings.Z=F.reference.Z := by
  change yZ (freeWordRead (F.base.read 1)) =
    testZ F.pair.separation (1/Real.pi^2)
  unfold yZ testZ
  simp_rw [freeZ_word_difference,mul_neg]
  rw [Finset.sum_neg_distrib,neg_neg]
  simp_rw [← integral_const_mul]
  rw [← integral_finset_sum]
  · apply integral_congr_ae
    filter_upwards [] with x
    rw [← Equiv.sum_comp (Equiv.addRight (1:Fin 4))]
    apply Finset.sum_congr rfl
    intro μ _
    simp [literalT,physicalPairKernel]
  · intro μ _
    apply Integrable.const_mul
    apply (off_origin F.pair.separation ?_)
    have hm : ContinuousOn (fun x:E4=>fderiv ℝ physicalPairKernel x
        (EuclideanSpace.single (μ+1) 1)) {z|z≠0} :=
      (physicalPairKernel_smooth.continuousOn_fderiv_of_isOpen
        isClosed_singleton.isOpen_compl (by simp)).clm_apply continuousOn_const
    exact hm.congr fun x hx=>physicalPairDerivative_line x hx _

end
end ChargeCalibration

#print axioms ChargeCalibration.actual_free_Z
