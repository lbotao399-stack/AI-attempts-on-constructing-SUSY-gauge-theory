import Mathlib

/-!
# Almost everywhere Fourier inversion for an integrable amplitude and its integrable transform
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace ContDiff FourierTransform
open MeasureTheory Topology Filter
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 4800

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
variable {f g : V → ℂ}

theorem regular_test_transform (a : ContDiff ℝ ∞ g) (b : HasCompactSupport g) :
    Integrable (𝓕 g) ∧ Integrable (𝓕⁻ g) := by
  have d (k n : ℕ) : ∃ C : ℝ, ∀ x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n g x‖ ≤ C := by
    have h : HasCompactSupport (fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n g x‖) :=
      ((b.iteratedFDeriv (𝕜:=ℝ) n).norm).mul_left (f:=fun x => ‖x‖^k)
    obtain ⟨C,t⟩ := h.exists_bound_of_continuous ((continuous_norm.pow k).mul
      (a.continuous_iteratedFDeriv (m:=n) (by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤))).norm)
    exact ⟨C,fun x => (le_abs_self _).trans (t x)⟩
  let h : SchwartzMap V ℂ := ⟨g,a,d⟩
  have u : Integrable (𝓕 g) := (SchwartzMap.fourierTransformCLM ℂ h).integrable
  exact ⟨u,by simpa only [←Real.fourierIntegralInv_eq_fourierIntegral_neg] using u.comp_neg⟩

theorem regular_flip (a : Integrable f) (b : Integrable g) :
    ∫ x, 𝓕 f x * g x = ∫ x, f x * 𝓕 g x := by
  have s : (innerₗ V).flip = innerₗ V := by
    ext x y
    exact real_inner_comm x y
  simpa only [smul_eq_mul,Real.fourierIntegral,s] using
    (VectorFourier.integral_fourierIntegral_smul_eq_flip (L:=innerₗ V)
      Real.continuous_fourierChar continuous_inner a b)

theorem regular_inv_flip (a : Integrable f) (b : Integrable g) :
    ∫ x, 𝓕⁻ f x * g x = ∫ x, f x * 𝓕⁻ g x := by
  have s : (-innerₗ V).flip = -innerₗ V := by
    ext x y
    exact congrArg Neg.neg (real_inner_comm x y)
  simpa only [smul_eq_mul,Real.fourierIntegralInv,s] using
    (VectorFourier.integral_fourierIntegral_smul_eq_flip (L:=-innerₗ V)
      Real.continuous_fourierChar (continuous_inner.neg) a b)

theorem regular_inversion (a : Integrable f) (b : Integrable (𝓕 f))
    (c : Continuous (𝓕⁻ (𝓕 f))) :
    ∀ᵐ x, f x = 𝓕⁻ (𝓕 f) x := by
  apply ae_eq_of_integral_contDiff_smul_eq a.locallyIntegrable c.locallyIntegrable
  intro φ h k
  let q := fun x => (φ x:ℂ)
  have u : ContDiff ℝ ∞ q := Complex.ofRealCLM.contDiff.comp h
  have v : HasCompactSupport q := k.comp_left (show ((0:ℝ):ℂ) = 0 from Complex.ofReal_zero)
  have m : Integrable q := u.continuous.integrable_of_hasCompactSupport v
  obtain ⟨n,p⟩ := regular_test_transform u v
  have z := regular_flip a p
  rw [u.continuous.fourier_inversion_inv m n] at z
  have y := z.symm.trans (regular_inv_flip b m).symm
  simp only [←Complex.coe_smul,smul_eq_mul]
  simpa only [q,mul_comm] using y

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.regular_test_transform
#print axioms XuGap.MagneticGrid.regular_flip
#print axioms XuGap.MagneticGrid.regular_inv_flip
#print axioms XuGap.MagneticGrid.regular_inversion
