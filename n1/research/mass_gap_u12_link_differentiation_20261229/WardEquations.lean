import XuGap.WardUndivided
import XuGap.WardHaar

/-!
# Full link equation inside the original gauge integral
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured

variable {n : ℕ} [NeZero n] (R : LinkRotation n) (β m : ℝ) (x : Bra (Slot n))

omit [NeZero n] in
theorem along_haar {f : Config n → ℂ} (h : ∀ U, Along R.flow f U) :
    (∫ U, velocity R.flow f U ∂linkMeasure n) = 0 := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun U => (h U).1
  have hd : Continuous (velocity R.flow f) :=
    continuous_iff_continuousAt.mpr fun U => (h U).2.1
  exact original_haar_ward R.g R.shift f _ hc hd (fun U => (h U).at_zero)

theorem amplitude_velocity :
    velocity R.flow (amplitude β m x) = response R β m x :=
  funext fun U => (amplitude_derivative R β m x U).deriv

theorem response_continuous : Continuous (response R β m x) := by
  rw [← amplitude_velocity]
  exact continuous_iff_continuousAt.mpr fun U => (along_amplitude R β m x U).2.1

theorem response_integrable : Integrable (response R β m x) (linkMeasure n) := by
  letI := links_probability n
  exact (response_continuous R β m x).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem link_equation : (∫ U, response R β m x U ∂linkMeasure n) = 0 := by
  rw [← amplitude_velocity]
  exact along_haar R (along_amplitude R β m x)

variable {c : Config n → ℂ}

def productResponse (c : Config n → ℂ) (U : Config n) : ℂ :=
  velocity R.flow c U * amplitude β m x U + c U * response R β m x U

theorem product_velocity (hc : ∀ U, Along R.flow c U) :
    velocity R.flow (fun V => c V * amplitude β m x V) = productResponse R β m x c := by
  funext U
  have hd := (hc U).at_zero.mul (amplitude_derivative R β m x U)
  simpa only [velocity,productResponse,R.flow.zero] using hd.deriv

theorem product_continuous (hc : ∀ U, Along R.flow c U) :
    Continuous (productResponse R β m x c) := by
  rw [← product_velocity R β m x hc]
  exact continuous_iff_continuousAt.mpr fun U =>
    ((hc U).times (along_amplitude R β m x U)).2.1

theorem product_equation (hc : ∀ U, Along R.flow c U) :
    (∫ U, productResponse R β m x c U ∂linkMeasure n) = 0 := by
  rw [← product_velocity R β m x hc]
  exact along_haar R fun U => (hc U).times (along_amplitude R β m x U)

#print axioms XuGap.Measured.along_haar
#print axioms XuGap.Measured.amplitude_velocity
#print axioms XuGap.Measured.response_continuous
#print axioms XuGap.Measured.response_integrable
#print axioms XuGap.Measured.link_equation
#print axioms XuGap.Measured.productResponse
#print axioms XuGap.Measured.product_velocity
#print axioms XuGap.Measured.product_continuous
#print axioms XuGap.Measured.product_equation

end XuGap.Measured
