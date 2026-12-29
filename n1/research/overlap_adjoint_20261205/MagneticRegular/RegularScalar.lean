import RegularDecay

/-!
# A smooth representative of every compactly localized scalar pairing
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

theorem scalar_cover_smooth (hu : LocallyIntegrable u) (t : weakCover ε u)
    (a : ContDiff ℝ ∞ f) (b : HasCompactSupport f) :
    ∃ g : Vec → ℂ, ContDiff ℝ ∞ g ∧ ∀ᵐ x, ⟪u x,f x⟫_ℂ = g x := by
  let h (x : Vec) := ⟪u x,f x⟫_ℂ
  have k : Integrable h := regular_pairing hu a.continuous b
  have c : MeasurePreserving flatCoordinates :=
    EuclideanSpace.volume_preserving_measurableEquiv (Fin 4)
  have d : MeasurePreserving flatCoordinates.symm :=
    (EuclideanSpace.volume_preserving_measurableEquiv (Fin 4)).symm
  have r (n : ℕ) : ∃ C : ℝ, ∀ p, (1+‖p‖)^n * ‖𝓕 (h ∘ flatCoordinates) p‖ ≤ C := by
    have e := cover_read_decay hu t n a b
    rw [cover_read_fourier] at e
    exact e
  obtain ⟨g,v,w⟩ := regular_density ((c.integrable_comp k.1).mpr k) r
  refine ⟨_,v.comp flatCoordinates.symm.contDiff,?_⟩
  simpa only [Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply] using
    d.quasiMeasurePreserving.ae w

theorem paired_components (hu : LocallyIntegrable u) (t : weakCover ε u)
    {χ : Vec → ℝ} (a : ContDiff ℝ ∞ χ) (b : HasCompactSupport χ) (v : Fiber) :
    ∃ g : Vec → ℂ, ContDiff ℝ ∞ g ∧ ∀ᵐ x, g x = ⟪v,χ x • u x⟫_ℂ := by
  have k : HasCompactSupport (fun x => χ x • v) := b.smul_right (f':=fun _ => v)
  obtain ⟨g,c,h⟩ := scalar_cover_smooth hu t (a.smul contDiff_const) k
  refine ⟨_,Complex.conjCLE.contDiff.comp c,?_⟩
  filter_upwards [h] with x e
  change conj (g x) = _
  rw [←e,inner_conj_symm,inner_smul_right_eq_smul,inner_smul_left_eq_smul]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.scalar_cover_smooth
#print axioms XuGap.MagneticGrid.paired_components
