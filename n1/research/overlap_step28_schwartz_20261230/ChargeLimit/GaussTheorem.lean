import ChargeLimit.GaussProduct

/-! The Gaussian mass equals the standard product divided by the positive square root of the free Hessian determinant. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Asymptotic

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open LocalHaar (Space put get)
open Chart (diag hessian)
variable {x : Links E} {u : Space E} {A q : Links E → ℝ} {a t M : ℝ}

namespace Gaussian
open Module LinearMap.BilinForm
open LocalHaar (Space)

variable {T : Space E ≃ₗ[ℝ] Space E}

lemma Frame.integral (h : Frame A T) :
    gaussianMass A = standard E / Real.sqrt (determinant A) := by
  let L := T.toLinearMap.toContinuousLinearMap
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (f:=T) (f':=fun _ => L) (fun _ _ => L.hasFDerivAt.hasFDerivWithinAt)
    T.injective.injOn (normal A)
  rw [image_univ,T.surjective.range_eq,setIntegral_univ,setIntegral_univ] at he
  change gaussianMass A = ∫ u, |LinearMap.det T.toLinearMap| • normal A (T u) at he
  simp only [smul_eq_mul,normal,h.square] at he
  rw [integral_const_mul,h.jacobian,standard_mass] at he
  rw [he,div_eq_mul_inv,mul_comm]

theorem evaluate (P : Phase A) :
    0 < determinant A ∧ gaussianMass A = standard E / Real.sqrt (determinant A) := by
  obtain ⟨T,hT⟩ := normalize P
  exact ⟨Frame.det_pos hT,Frame.integral hT⟩

theorem log_mass (P : Phase A) :
    Real.log (gaussianMass A) =
      Real.log (standard E) - Real.log (determinant A) / 2 := by
  obtain ⟨hp,he⟩ := evaluate P
  rw [he,Real.log_div (standard_pos E).ne' (Real.sqrt_pos.mpr hp).ne',Real.log_sqrt hp.le]

end Gaussian

end ChargeLimit.Asymptotic
