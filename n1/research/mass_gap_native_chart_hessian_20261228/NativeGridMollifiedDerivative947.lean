import XuGap.NativeGridKernelDerivative947
import XuGap.NativeGridMollifier947
namespace XuGap.NativeGridMollifiedDerivative947
noncomputable section
open MeasureTheory
open scoped ENNReal Convolution
open XuGap.NativeGridCells947 XuGap.NativeGridMollifier947 XuGap.NativeGridShift947
open XuGap.NativeGridPeriodicLp947 XuGap.NativeGridKernelDerivative947

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

def negativeKernel (ell:ℝ) (he:0<ell) : Position→ℝ := fun w=>smoothingDensity ell he (-w)

theorem negativeKernel_contDiff (ell:ℝ) (he:0<ell) :
    ContDiff ℝ 2 (negativeKernel ell he) :=
  (smoothingDensity_contDiff ell he 2).comp contDiff_neg

theorem negativeKernel_compact (ell:ℝ) (he:0<ell) :
    HasCompactSupport (negativeKernel ell he) :=
  (smoothingDensity_compact ell he).comp_homeomorph (Homeomorph.neg Position)

def multiplyKernel : E→L[ℝ]ℝ→L[ℝ]E :=
  (ContinuousLinearMap.lsmul ℝ ℝ).flip

def kernelDeriv1 : E→L[ℝ](Position→L[ℝ]ℝ)→L[ℝ](Position→L[ℝ]E) :=
  (multiplyKernel (E:=E)).precompR Position

/-- Actual smoothed lattice row is the true convolution of its
piecewise constant chart step with the reflected normalized kernel. -/
theorem smoothStep_convolution (n:ℕ) (hn:0<n) (v:Site n→E) (ell:ℝ) (he:0<ell) :
    smoothStep n hn v ell he=periodicStep n hn v ⋆[multiplyKernel,volume] negativeKernel ell he := by
  have hflip := convolution_flip (L:=multiplyKernel (E:=E)) (μ:=volume) (f:=periodicStep n hn v) (g:=negativeKernel ell he)
  rw [←hflip]
  funext x
  unfold smoothStep smoothingMeasure
  rw [integral_withDensity_eq_integral_toReal_smul ((smoothingDensity_contDiff ell he 0).continuous.measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (smoothingDensity_nonneg ell he _)]
  rw [MeasureTheory.convolution_def]
  change (∫ w,smoothingDensity ell he w • periodicStep n hn v (x+w))=
      ∫ w,smoothingDensity ell he (-w) • periodicStep n hn v (x-w)
  simpa only [sub_eq_add_neg] using (integral_neg_eq_self (f:=fun w:Position=>smoothingDensity ell he w • periodicStep n hn v (x+w)) volume).symm

/-- First derivatives act on the reflected kernel. -/
theorem smoothStep_fderiv (n:ℕ) (hn:0<n) (v:Site n→E) (ell:ℝ) (he:0<ell) :
    fderiv ℝ (smoothStep n hn v ell he)=
      periodicStep n hn v ⋆[kernelDeriv1 (E:=E),volume] fderiv ℝ (negativeKernel ell he) := by
  have hC := negativeKernel_contDiff ell he
  have hK := negativeKernel_compact ell he
  have hf := periodicStep_locallyIntegrable n hn v
  rw [smoothStep_convolution]
  funext x
  exact (hK.hasFDerivAt_convolution_right multiplyKernel hf (hC.of_le (by norm_num)) x).fderiv

/-- Differentiate in one fixed direction before applying the second
kernel differentiation. This avoids building a nested bilinear
operator in the convolution while retaining the full Hessian. -/
theorem smoothStep_directional_fderiv2 (n:ℕ) (hn:0<n) (v:Site n→E) (ell:ℝ) (he:0<ell)
    (x a b:Position) :
    fderiv ℝ (fderiv ℝ (smoothStep n hn v ell he)) x a b=
      ∫ w, (fderiv ℝ (fderiv ℝ (negativeKernel ell he)) (x-w) a b) • periodicStep n hn v w := by
  let K:=fun w:Position=>fderiv ℝ (negativeKernel ell he) w b
  have hKc : HasCompactSupport K := (negativeKernel_compact ell he).fderiv ℝ |>.mono (fun w hw=> by intro hzero; apply hw; simp [K,hzero])
  have hKd : ContDiff ℝ 1 K := ((negativeKernel_contDiff ell he).fderiv_right (by norm_num : 1+1≤(2:WithTop ℕ∞))).clm_apply contDiff_const
  have hKf (z:Position) : fderiv ℝ K z a = fderiv ℝ (fderiv ℝ (negativeKernel ell he)) z a b:=by
    have hd:=(((negativeKernel_contDiff ell he).fderiv_right (by norm_num : 1+1≤(2:WithTop ℕ∞))).differentiable (by norm_num) z).hasFDerivAt
    have hh:=((ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp z hd).fderiv
    rw [show fderiv ℝ K z=(ContinuousLinearMap.apply ℝ ℝ b).comp (fderiv ℝ (fderiv ℝ (negativeKernel ell he)) z) from hh]
    rfl
  have h1 : (fun z=>fderiv ℝ (smoothStep n hn v ell he) z b)=periodicStep n hn v ⋆[multiplyKernel (E:=E),volume] K := by
    rw [smoothStep_fderiv]
    funext z
    rw [convolution_def,convolution_def]
    have hi := ((negativeKernel_compact ell he).fderiv ℝ).convolutionExists_right (kernelDeriv1 (E:=E))
      (periodicStep_locallyIntegrable n hn v)
      (((negativeKernel_contDiff ell he).fderiv_right (by norm_num : 0+1≤(2:WithTop ℕ∞))).continuous) z
    rw [ContinuousLinearMap.integral_apply hi b]
    rfl
  have hD:=(((smoothStep_contDiff n hn v ell he).fderiv_right (by norm_num : 1+1≤(2:WithTop ℕ∞))).differentiable (by norm_num) x).hasFDerivAt
  have hEval:=((ContinuousLinearMap.apply ℝ E b).hasFDerivAt.comp x hD).fderiv
  have hEq : fderiv ℝ (fun z=>fderiv ℝ (smoothStep n hn v ell he) z b) x a=
      fderiv ℝ (fderiv ℝ (smoothStep n hn v ell he)) x a b:=by
    change (fderiv ℝ ((ContinuousLinearMap.apply ℝ E b) ∘ fderiv ℝ (smoothStep n hn v ell he)) x) a = _
    rw [hEval]; rfl
  rw [←hEq,h1, (hKc.hasFDerivAt_convolution_right (multiplyKernel (E:=E)) (periodicStep_locallyIntegrable n hn v) hKd x).fderiv, convolution_def]
  have hi := (hKc.fderiv ℝ).convolutionExists_right (kernelDeriv1 (E:=E)) (periodicStep_locallyIntegrable n hn v)
    ((hKd.fderiv_right (by norm_num : 0+1≤(1:WithTop ℕ∞))).continuous) x
  change (∫ w, kernelDeriv1 (E:=E) (periodicStep n hn v w) (fderiv ℝ K (x-w))) a = _
  rw [ContinuousLinearMap.integral_apply hi a]
  congr 1
  funext w
  change (fderiv ℝ K (x-w) a) • periodicStep n hn v w = _
  rw [hKf]

end
end XuGap.NativeGridMollifiedDerivative947
#print axioms XuGap.NativeGridMollifiedDerivative947.negativeKernel_contDiff
#print axioms XuGap.NativeGridMollifiedDerivative947.negativeKernel_compact
#print axioms XuGap.NativeGridMollifiedDerivative947.smoothStep_convolution
#print axioms XuGap.NativeGridMollifiedDerivative947.smoothStep_fderiv

#print axioms XuGap.NativeGridMollifiedDerivative947.smoothStep_directional_fderiv2
