import XuGap.OriginalU05OSCompletion851
import XuGap.OriginalU05OSContractionScalar851
open scoped InnerProductSpace
namespace XuGap.NativeSchwartz
noncomputable section
variable {V H : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
theorem originalU05OSWordContraction851 (read : V →ₗ[ℂ] H)
    (T : ℝ → V →ₗ[ℂ] V) (t : ℝ) (ht : 0 ≤ t) (x : V)
    (hMul : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → T a (T b x) = T (a+b) x)
    (hSym : ∀ a : ℝ, 0 ≤ a → ∀ y z : V,
      ⟪read (T a y),read z⟫_ℂ = ⟪read y,read (T a z)⟫_ℂ)
    (C : ℝ) (hBound : ∀ a ≥ 0, ‖⟪read x,read (T a x)⟫_ℂ‖ ≤ C) :
    ‖read (T t x)‖ ≤ ‖read x‖ := by
  let q (n : ℕ) := ‖read (T ((2:ℝ)^n*t) x)‖^2
  have hp (n : ℕ) : 0 ≤ (2:ℝ)^n*t := mul_nonneg (by positivity) ht
  have he (n : ℕ) : ⟪read (T ((2:ℝ)^n*t) x),read (T ((2:ℝ)^n*t) x)⟫_ℂ =
      ⟪read x,read (T ((2:ℝ)^(n+1)*t) x)⟫_ℂ := by
    rw [hSym _ (hp n),hMul _ _ (hp n) (hp n)]
    congr 3
    rw [pow_succ]
    ring
  have hNorm (n : ℕ) :
      q n = ‖⟪read x,read (T ((2:ℝ)^(n+1)*t) x)⟫_ℂ‖ := by
    rw [←he,inner_self_eq_norm_sq_to_K]
    simp [q, RCLike.norm_ofReal]
  have hq := originalU05OSContractionScalar851 q C (‖read x‖^2)
    (by positivity) (fun n => sq_nonneg _) (fun n => (hNorm n).trans_le (hBound _ (hp (n+1))))
    (fun n => by
      have h := norm_inner_le_norm (𝕜 := ℂ) (read x) (read (T ((2:ℝ)^(n+1)*t) x))
      rw [←hNorm] at h
      have h' := pow_le_pow_left₀ (show 0 ≤ q n from sq_nonneg _) h 2
      simpa only [q,mul_pow] using h')
  have hz := hq 0
  simp [q] at hz
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by nlinarith)
#print axioms originalU05OSWordContraction851
end
end XuGap.NativeSchwartz
