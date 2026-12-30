# Exact strict replay source

SHA256 ba63b30bcb4c507697c63ee1d7c8dc4ac7392ef6724d4931eda212a74e87b32c; exact author Target blob967fa99dc901bf0d66349b641fde1156cf62364c, Target.olean SHA e561dbe01d03ac056413d070810f2ec9f997a75deadcba32cbe8d72a16259a6a. Pinned Lean4.32.0 commit8c9756b28d64dab099da31a4c09229a9e6a2ef35. Direct command with LEAN_PATH author-39a-proof and pinned upstream/project/lib and nine package lib caches, LEAN_NUM_THREADS=1 lean --trust=0 -DwarningAsError=true -o Step19ConeExpectation.olean Step19ConeExpectation.lean. Exit0; only standard axioms report. OleanSHA263605c4ea4b79fdc20bd1fc6c7e7194b99c79f38975f5867d050b7db4037dda; logSHAef5e62f0358d89da1ab57106c6e31b7931a85f21115d9680a2a6ed240f817f54. Optional simp simprocs disabled to avoid pinned debug panic; no kernel assumption. This proves actual expectation cone conditional on Supersymmetry object, not joint spectral cone or continuum existence.

```lean
import Paper.Target

set_option simprocs false
namespace Paper
open Matrix Complex
open scoped InnerProductSpace
noncomputable section

private lemma two_gram_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u₀ u₁ v₀ v₁ : H) :
    ‖⟪u₀,u₁⟫_ℂ + ⟪v₁,v₀⟫_ℂ‖ ^ 2 ≤
      (‖u₀‖ ^ 2 + ‖v₀‖ ^ 2) * (‖u₁‖ ^ 2 + ‖v₁‖ ^ 2) := by
  have h : ‖⟪u₀,u₁⟫_ℂ + ⟪v₁,v₀⟫_ℂ‖ ≤ ‖u₀‖ * ‖u₁‖ + ‖v₁‖ * ‖v₀‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm u₀ u₁) (norm_inner_le_norm v₁ v₀))
  have hz := norm_nonneg (⟪u₀,u₁⟫_ℂ + ⟪v₁,v₀⟫_ℂ)
  have h' := mul_le_mul h h hz (le_trans hz h)
  nlinarith [sq_nonneg (‖u₀‖ * ‖v₁‖ - ‖v₀‖ * ‖u₁‖)]

private lemma re_sum_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) : (⟪x,x⟫_ℂ + ⟪y,y⟫_ℂ).re = ‖x‖^2 + ‖y‖^2 := by
  rw [Complex.add_re]
  exact congrArg₂ (·+·) (norm_sq_eq_re_inner (𝕜:=ℂ) x).symm (norm_sq_eq_re_inner (𝕜:=ℂ) y).symm

private lemma gram_re_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u₀ u₁ v₀ v₁ : H) :
    (⟪u₁,u₀⟫_ℂ + ⟪v₀,v₁⟫_ℂ).re = (⟪u₀,u₁⟫_ℂ + ⟪v₁,v₀⟫_ℂ).re := by
  rw [Complex.add_re, Complex.add_re]
  exact congrArg₂ (·+·) (inner_re_symm (𝕜:=ℂ) u₁ u₀) (inner_re_symm (𝕜:=ℂ) v₀ v₁)

private lemma gram_im_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u₀ u₁ v₀ v₁ : H) :
    (⟪u₁,u₀⟫_ℂ + ⟪v₀,v₁⟫_ℂ).im = -(⟪u₀,u₁⟫_ℂ + ⟪v₁,v₀⟫_ℂ).im := by
  rw [Complex.add_im, Complex.add_im]
  have h := inner_im_symm (𝕜:=ℂ) u₁ u₀
  have k := inner_im_symm (𝕜:=ℂ) v₀ v₁
  change (⟪u₁,u₀⟫_ℂ).im = -(⟪u₀,u₁⟫_ℂ).im at h
  change (⟪v₀,v₁⟫_ℂ).im = -(⟪v₁,v₀⟫_ℂ).im at k
  rw [h,k]
  ring

private lemma re2add (x y : ℂ) : (2*(x+y)).re = 2*(x.re+y.re) := by
  simp only [Complex.mul_re, Complex.add_re]
  norm_num
private lemma re2subI (x y : ℂ) : (2*(x-I*y)).re=2*(x.re+y.im) := by
  simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im]
  norm_num
private lemma re2addI (x y : ℂ) : (2*(x+I*y)).re=2*(x.re-y.im) := by
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im]
  norm_num
  ring
private lemma im2subI (x y : ℂ) : (2*(x-I*y)).im=2*(x.im-y.re) := by
  simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.mul_re]
  norm_num
private lemma im2addI (x y : ℂ) : (2*(x+I*y)).im=2*(x.im+y.re) := by
  simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re]
  norm_num

private lemma two_gram_cone {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u₀ u₁ v₀ v₁ : H) (z₀ z₁ z₂ z₃ : ℂ)
    (h₀₀ : ⟪u₀,u₀⟫_ℂ+⟪v₀,v₀⟫_ℂ=2*(z₂+z₃))
    (h₁₁ : ⟪u₁,u₁⟫_ℂ+⟪v₁,v₁⟫_ℂ=2*(-z₂+z₃))
    (h₀₁ : ⟪u₀,u₁⟫_ℂ+⟪v₁,v₀⟫_ℂ=2*(z₀-I*z₁))
    (h₁₀ : ⟪u₁,u₀⟫_ℂ+⟪v₀,v₁⟫_ℂ=2*(z₀+I*z₁)) :
    0 ≤ z₃.re ∧ z₀.re^2+z₁.re^2+z₂.re^2 ≤ z₃.re^2 := by
  have hre := gram_re_symm u₀ u₁ v₀ v₁
  rw [h₁₀,h₀₁,re2addI,re2subI] at hre
  have him := gram_im_symm u₀ u₁ v₀ v₁
  rw [h₁₀,h₀₁,im2addI,im2subI] at him
  have hi0 : z₀.im=0 := by linarith
  have hi1 : z₁.im=0 := by linarith
  have a := re_sum_inner u₀ v₀
  rw [h₀₀,re2add] at a
  have b := re_sum_inner u₁ v₁
  rw [h₁₁,re2add,Complex.neg_re] at b
  have hdet := two_gram_bound u₀ u₁ v₀ v₁
  rw [h₀₁, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,re2subI,im2subI,hi0,hi1] at hdet
  rw [← a, ← b] at hdet
  have h0 : 0 ≤ ‖u₀‖^2+‖v₀‖^2 := by positivity
  have h1 : 0 ≤ ‖u₁‖^2+‖v₁‖^2 := by positivity
  constructor
  · linarith
  · nlinarith

private lemma sigma00_sum (q : Fin 4 → ℂ) :
    (∑ μ, sigma μ 0 0 * q μ) = q 2 + q 3 := by
  rw [Fin.sum_univ_four]
  change (0:ℂ)*q 0 + 0*q 1 + 1*q 2 + 1*q 3 = _
  ring
private lemma sigma11_sum (q : Fin 4 → ℂ) :
    (∑ μ, sigma μ 1 1 * q μ) = -q 2 + q 3 := by
  rw [Fin.sum_univ_four]
  change (0:ℂ)*q 0 + 0*q 1 + (-1)*q 2 + 1*q 3 = _
  ring
private lemma sigma01_sum (q : Fin 4 → ℂ) :
    (∑ μ, sigma μ 0 1 * q μ) = q 0 - I * q 1 := by
  rw [Fin.sum_univ_four]
  change (1:ℂ)*q 0 + (-I)*q 1 + 0*q 2 + 0*q 3 = _
  ring
private lemma sigma10_sum (q : Fin 4 → ℂ) :
    (∑ μ, sigma μ 1 0 * q μ) = q 0 + I * q 1 := by
  rw [Fin.sum_univ_four]
  change (1:ℂ)*q 0 + I*q 1 + 0*q 2 + 0*q 3 = _
  ring
private lemma lorentz_sum (p : Fin 4 → ℝ) :
    lorentzForm p p = p 3^2 - (p 0^2 + p 1^2 + p 2^2) := by
  unfold lorentzForm
  rw [Fin.sum_univ_four]
  change (-1:ℝ)*p 0*p 0 + (-1)*p 1*p 1 + (-1)*p 2*p 2 + 1*p 3*p 3 = _
  ring

/-- On the exact author domain, the supercharge algebra forces the vector of
real momentum expectation values into the forward (+---) cone. It is not
a joint spectral cone theorem. -/
theorem supersymmetry_expectation_cone {T : QuantumTheory} (S : Supersymmetry T)
    (ψ : T.domain) :
    let p : Fin 4 → ℝ := fun μ => (⟪(ψ:T.H), T.momentum μ ψ⟫_ℂ).re
    0 ≤ p 3 ∧ 0 ≤ lorentzForm p p := by
  let q : Fin 4 → ℂ := fun μ => ⟪(ψ:T.H), T.momentum μ ψ⟫_ℂ
  let p : Fin 4 → ℝ := fun μ => (q μ).re
  let u := fun α => S.Qstar α ψ
  let v := fun α => S.Q α ψ
  let A : Fin 2 → Fin 2 → ℂ := fun i j => ⟪u i, u j⟫_ℂ + ⟪v j, v i⟫_ℂ
  change 0 ≤ p 3 ∧ 0 ≤ lorentzForm p p
  have h00 : A 0 0 = 2 * (q 2 + q 3) := by
    have h := S.algebra 0 0 ψ ψ
    change A 0 0 = 2 * (∑ μ, sigma μ 0 0 * q μ) at h
    rw [sigma00_sum] at h
    exact h
  have h11 : A 1 1 = 2 * (-q 2 + q 3) := by
    have h := S.algebra 1 1 ψ ψ
    change A 1 1 = 2 * (∑ μ, sigma μ 1 1 * q μ) at h
    rw [sigma11_sum] at h
    exact h
  have h01 : A 0 1 = 2 * (q 0 - I * q 1) := by
    have h := S.algebra 0 1 ψ ψ
    change A 0 1 = 2 * (∑ μ, sigma μ 0 1 * q μ) at h
    rw [sigma01_sum] at h
    exact h
  have h10 : A 1 0 = 2 * (q 0 + I * q 1) := by
    have h := S.algebra 1 0 ψ ψ
    change A 1 0 = 2 * (∑ μ, sigma μ 1 0 * q μ) at h
    rw [sigma10_sum] at h
    exact h
  have h := two_gram_cone (u 0) (u 1) (v 0) (v 1) (q 0) (q 1) (q 2) (q 3) h00 h11 h01 h10
  refine ⟨h.1,?_⟩
  rw [lorentz_sum]
  exact sub_nonneg.mpr h.2

end
end Paper
#print axioms Paper.supersymmetry_expectation_cone

```