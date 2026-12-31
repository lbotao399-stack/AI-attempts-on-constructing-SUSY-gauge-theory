import XuGap.CircleGradient

/-!
# Homogeneous extension from directions of unit time component
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

theorem conj_real_smul (c : ℝ) (u : WeylPair) :
    conj ((c : ℂ) • u) = (c:ℂ) • conj u := by
  ext i
  simp [mul_comm]

theorem spinRay_scale (c : ℝ) (u : WeylPair) :
    spinRay ((c : ℂ) • u) = (c^2:ℝ) • spinRay u := by
  apply ext_inner_left ℝ
  intro k
  apply Complex.ofReal_injective
  rw [real_inner_smul_right,Complex.ofReal_mul,Complex.ofReal_pow,
    spinRay_pair,spinRay_pair,conj_real_smul]
  simp only [spinSymbol,Pi.smul_apply,smul_eq_mul]
  ring

theorem unit_spinor {u : WeylPair} (hu : u ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ spinRay ((c:ℂ) • u) 0 = 1 := by
  have ht := spinRay_pos hu
  refine ⟨(√(spinRay u 0))⁻¹,by positivity,?_⟩
  rw [spinRay_scale,PiLp.smul_apply,smul_eq_mul,inv_pow,Real.sq_sqrt ht.le,
    inv_mul_cancel₀ ht.ne']

theorem onRay_scale {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    (A : SpinForm Y) (c : ℝ) (u : WeylPair) :
    onRay A ((c:ℂ) • u) = (c:ℂ)^3 • onRay A u := by
  unfold onRay
  rw [conj_real_smul]
  simp only [map_smul,LinearMap.smul_apply]
  module

theorem symbol_scale (χ : CompactTransfer) (c : ℝ) (u : WeylPair) :
    (χ.symbol ((c:ℂ) • u) (conj ((c:ℂ) • u))).test =
      (c:ℂ)^2 • (χ.symbol u (conj u)).test := by
  change χ.spinTest _ _ = _ • χ.spinTest u (conj u)
  simp only [conj_real_smul,map_smul,LinearMap.smul_apply,smul_smul,pow_two]

theorem ray_scale_cancel {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    (A : 𝓢(Momentum,ℂ) →ₗ[ℂ] SpinForm Y)
    (G : WeylPair →ₗ[ℂ] 𝓢(Momentum,ℂ) →ₗ[ℂ] Y)
    (w : Momentum)
    (h : ∀ u : WeylPair, spinRay u 0 = 1 → ⟪w,spinRay u⟫_ℝ = 0 →
      ∀ χ : CompactTransfer, (∀ k ∈ tsupport χ.f, ⟪k,spinRay u⟫_ℝ ≠ 0) →
        onRay (A χ.test) u = G (conj u) (χ.symbol u (conj u)).test) :
    CircleGradient A w := by
  let g : WeylPair →ₗ[ℂ] 𝓢(Momentum,ℂ) → Y :=
    { toFun := fun u => G u
      map_add' := fun x y => by funext f; simp
      map_smul' := fun c x => by funext f; simp }
  refine ⟨g,fun u hu hw χ hχ => ?_⟩
  obtain ⟨c,hc,he⟩ := unit_spinor hu
  have hn := h _ he (by rw [spinRay_scale,real_inner_smul_right,hw,mul_zero]) χ
    (fun k hk => by
      rw [spinRay_scale,real_inner_smul_right]
      exact mul_ne_zero (pow_ne_zero 2 hc.ne') (hχ k hk))
  rw [onRay_scale,symbol_scale,conj_real_smul] at hn
  simp only [map_smul,LinearMap.smul_apply,
    smul_smul] at hn
  exact smul_right_injective Y (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr hc.ne')) hn

end XuGap
