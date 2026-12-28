import Mathlib
namespace XuGap.MagneticFourierXDerivative947
open MeasureTheory Set Metric Filter
open scoped Topology

noncomputable section

/-- For a C¹ magnetic section on the cover, Fourier extraction in the
compact unit y-circle commutes with ∂x. The dominating constant is
obtained from continuity on [x₀−1,x₀+1] × S¹, so it is uniform in the
integrated y variable. This uses the actual normalized Haar measure. -/
theorem magneticCoeff_x_derivative
    (u ux : ℝ → UnitAddCircle → ℂ)
    (hu : Continuous (fun p : ℝ×UnitAddCircle => u p.1 p.2))
    (hux : Continuous (fun p : ℝ×UnitAddCircle => ux p.1 p.2))
    (hderiv : ∀ x y, HasDerivAt (fun t => u t y) (ux x y) x)
    (k : ℤ) (x0 : ℝ) :
    HasDerivAt (fun x => fourierCoeff (u x) k) (fourierCoeff (ux x0) k) x0 := by
  let F : ℝ → UnitAddCircle → ℂ := fun x y => fourier (-k) y * u x y
  let F' : ℝ → UnitAddCircle → ℂ := fun x y => fourier (-k) y * ux x y
  let μ : Measure UnitAddCircle := AddCircle.haarAddCircle
  have hFc : Continuous (fun p : ℝ×UnitAddCircle => F p.1 p.2) :=
    ((fourier (-k) : C(UnitAddCircle,ℂ)).continuous.comp continuous_snd).mul hu
  have hF'c : Continuous (fun p : ℝ×UnitAddCircle => F' p.1 p.2) :=
    ((fourier (-k) : C(UnitAddCircle,ℂ)).continuous.comp continuous_snd).mul hux
  have hFi (x : ℝ) : Integrable (F x) μ := by
    have h := hFc.comp (continuous_const.prodMk continuous_id : Continuous (fun y : UnitAddCircle => (x,y)))
    exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF'i : AEStronglyMeasurable (F' x0) μ := by
    have h := hF'c.comp (continuous_const.prodMk continuous_id : Continuous (fun y : UnitAddCircle => (x0,y)))
    exact h.aestronglyMeasurable
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := x0-1) (b := x0+1)).prod
    (isCompact_univ : IsCompact (univ : Set UnitAddCircle)) |>.exists_bound_of_continuousOn hF'c.continuousOn
  have hb : ∀ᵐ y ∂μ, ∀ x ∈ ball x0 1, ‖F' x y‖ ≤ B := by
    apply ae_of_all
    intro y x hx
    have hx' : |x-x0| < 1 := by simpa [Metric.mem_ball,Real.dist_eq] using hx
    have hh := abs_lt.mp hx'
    apply hB (x,y)
    exact ⟨⟨by linarith [hh.1],by linarith [hh.2]⟩,mem_univ y⟩
  have hdiff : ∀ᵐ y ∂μ, ∀ x ∈ ball x0 1, HasDerivAt (fun t => F t y) (F' x y) x := by
    apply ae_of_all
    intro y x hx
    exact (hderiv x y).const_mul (fourier (-k) y)
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := fun _ : UnitAddCircle => B)
    (x₀ := x0) (show 0 < (1:ℝ) by norm_num)
    (Filter.Eventually.of_forall (fun x => (hFi x).aestronglyMeasurable))
    (hFi x0) hF'i hb (integrable_const B) hdiff
  simpa only [fourierCoeff,smul_eq_mul,F,F',μ] using hh.2

end
end XuGap.MagneticFourierXDerivative947

#print axioms XuGap.MagneticFourierXDerivative947.magneticCoeff_x_derivative
