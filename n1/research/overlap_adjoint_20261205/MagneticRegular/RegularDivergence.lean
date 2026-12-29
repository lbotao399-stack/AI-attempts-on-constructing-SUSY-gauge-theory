import RegularFlux

/-!
# The differential identity for each current component and the full kinetic form
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace ContDiff FourierTransform BigOperators ComplexConjugate
open MeasureTheory Topology Filter
open XuGap.NativePTransitions947 (Vec Shift shiftVec)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2)
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5000

variable {ε : ℝ} {u f g : Vec → Fiber}

theorem spin_flux_axis (ε : ℝ) (i : Fin 4) (a : ContDiff ℝ ∞ u) (b : ContDiff ℝ ∞ f)
    (x : Vec) :
    fderiv ℝ (spinFlux i u f) x (e i) =
      ⟪u x,diracSpin i (covariant ε f i x)⟫_ℂ +
      ⟪diracSpin i (covariant ε u i x),f x⟫_ℂ := by
  have c := ((diracSpin i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (parallel_derivative ε (regular_two a) i x)
  change HasDerivAt (fun t => diracSpin i (parallel ε u i (x,t)))
    (diracSpin i (covariant ε u i x)) 0 at c
  have d := HasDerivAt.inner ℂ c (parallel_derivative ε (regular_two b) i x)
  have h : HasDerivAt (fun t : ℝ => spinFlux i u f (x+t • e i))
      (fderiv ℝ (spinFlux i u f) x (e i)) 0 :=
    (((regular_flux i a b).differentiable (by simp)) x).hasFDerivAt.hasLineDerivAt (e i)
  simp only [parallel_zero,parallel_flux] at d
  rw [dirac_spin_inner i (u x)] at d
  exact h.unique d

theorem spin_divergence (ε : ℝ) (a : ContDiff ℝ ∞ u) (b : ContDiff ℝ ∞ f) (x : Vec) :
    ∑ i, fderiv ℝ (spinFlux i u f) x (e i) =
      ⟪u x,continuumDirac ε f x⟫_ℂ + ⟪continuumDirac ε u x,f x⟫_ℂ := by
  simp only [spin_flux_axis ε _ a b x,Finset.sum_add_distrib,dirac_sum,inner_sum,sum_inner]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.spin_flux_axis
#print axioms XuGap.MagneticGrid.spin_divergence
