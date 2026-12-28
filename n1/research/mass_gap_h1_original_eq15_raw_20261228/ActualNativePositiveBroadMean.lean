import XuGap.ActualPositiveFrequencyMeasure
import XuGap.ActualBroadWeightFromPositive
import XuGap.ActualSpatialQuadratic
noncomputable section
open MeasureTheory Filter Topology Real
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (T : JointSpectrum H) (A : H→L[ℂ] H)

theorem actualPositiveSpatialMatrix_integral (τ : ℝ) (x:H) :
    (actualSpatialQuadratic T A (actualPositiveFrequencyMeasure τ) x).re =
      ∫ y,(actualPositiveWeight y).re*(actualSpatialMatrix T A x (splitPosition (shellShift τ y))).re := by
  letI := actualPositiveFrequencyMeasure_mass τ
  have hi := actualSpatialMatrix_integrable T A (actualPositiveFrequencyMeasure τ) x
  have he := (Complex.reCLM.integral_comp_comm hi).symm
  have hc : Continuous (fun z:FourMomentum=>T.U (-z) x) := (T.U_strong x).comp continuous_neg
  have hcont : Continuous (fun z:FourMomentum=>(actualSpatialMatrix T A x z).re) :=
    Complex.continuous_re.comp (hc.inner (A.continuous.comp hc))
  change (actualSpatialQuadratic T A (actualPositiveFrequencyMeasure τ) x).re =
      ∫ z,(actualSpatialMatrix T A x z).re ∂actualPositiveFrequencyMeasure τ at he
  rw [he,actualPositiveFrequencyMeasure_integral τ _ hcont]

theorem actualNativePositiveBroadMean {E r C : ℝ} (hr : 0<r) (hC : 0≤C)
    (hPos : ∀ τ:ℝ,0<τ→∀ x:H,T.cut E x=x →
      (actualSpatialQuadratic T A (actualPositiveFrequencyMeasure τ) x).re≤C*√τ*‖x‖^2) (n:ℕ) :
    ∃ D:ℝ,0≤D ∧ ∀ τ:ℝ,0<τ→∀ x:H,T.cut E x=x →
      (∫ y,actualBroadWeight (fun y=>(actualPositiveWeight y).re) n y*
        (actualSpatialMatrix T A x (splitPosition (r • shellShift τ y))).re)≤D*√τ*‖x‖^2 := by
  let s : ℝ := 1+(n:ℝ)
  have hs : 0<s := by unfold s; positivity
  refine ⟨s^5*C/√(r*s),by positivity,?_⟩
  intro τ hτ x hx
  let B (x':Momentum) := (actualSpatialMatrix T A x (splitPosition x')).re
  change (∫ y,actualBroadWeight (fun y=>(actualPositiveWeight y).re) n y*B (r • shellShift τ y))≤_
  rw [actualBroadWeight_rescale _ B n hr hτ]
  have h := hPos (τ/(r*s)) (div_pos hτ (mul_pos hr hs)) x hx
  rw [actualPositiveSpatialMatrix_integral T A] at h
  change s^5*(∫ y,(actualPositiveWeight y).re*B (shellShift (τ/(r*s)) y))≤_
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [Real.sqrt_div hτ.le]
  ring

#print axioms XuGap.actualPositiveSpatialMatrix_integral
#print axioms XuGap.actualNativePositiveBroadMean
end XuGap