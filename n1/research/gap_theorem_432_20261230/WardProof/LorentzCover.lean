import GoT.Lib.Lorentz
import WardDag.LorentzCover

open scoped ComplexConjugate InnerProductSpace

open Complex Matrix

noncomputable section

namespace GoT.WardProof

namespace LorentzCover

open Ward GoT.Lorentz XuGap

/-- `v·σ` for a vector of space. -/
def sg (v : Spatial) : M2 := !![(v 2 : ℂ), v 0 - I * v 1; v 0 + I * v 1, -v 2]

theorem sg_herm (v) : (sg v)ᴴ = sg v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sg, Matrix.conjTranspose_apply] <;> ring

theorem sg_neg (v) : sg (-v) = -sg v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sg] <;> ring

theorem mink_split (p : E4) : mink p = (p 0 : ℂ) • 1 + sg (splitPosition p).2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mink, pauli, sg, splitPosition, Fin.sum_univ_four] <;> ring

theorem inner3 (x y : Spatial) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem unit3 {n : Spatial} (h : ‖n‖ = 1) : (n 0 : ℂ) ^ 2 + (n 1 : ℂ) ^ 2 + (n 2 : ℂ) ^ 2 = 1 := by
  have := real_inner_self_eq_norm_sq n
  rw [h, inner3] at this
  have : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by linarith
  have k := congrArg ofReal this
  push_cast at k; exact k

theorem sg_det {n : Spatial} (h : ‖n‖ = 1) : (sg n).det = -1 := by
  rw [sg, det_fin_two_of]; linear_combination -unit3 h + (n 1 : ℂ) ^ 2 * I_sq

theorem sg_sq {n : Spatial} (h : ‖n‖ = 1) : sg n * sg n = 1 := by
  have e := unit3 h
  ext i j; fin_cases i <;> fin_cases j <;> simp [sg, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination e - (n 1 : ℂ) ^ 2 * I_sq
  · ring
  · ring
  · linear_combination e - (n 1 : ℂ) ^ 2 * I_sq

theorem sg_refl {n : Spatial} (h : ‖n‖ = 1) (x : Spatial) :
    sg (x - (2 * ⟪n, x⟫_ℝ) • n) = -(sg n * sg x * sg n) := by
  have e := unit3 h
  rw [inner3]
  ext i j; fin_cases i <;> fin_cases j <;> simp [sg, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (-(x 2 : ℂ)) * e + ((n 1 : ℂ) ^ 2 * x 2 - 2 * n 1 * n 2 * x 1) * I_sq
  · linear_combination (-(x 0 : ℂ) + I * x 1) * e + ((n 1 : ℂ) ^ 2 * x 0 - 2 * n 0 * n 1 * x 1 + I * n 1 ^ 2 * x 1) * I_sq
  · linear_combination (-(x 0 : ℂ) - I * x 1) * e + ((n 1 : ℂ) ^ 2 * x 0 - 2 * n 0 * n 1 * x 1 - I * n 1 ^ 2 * x 1) * I_sq
  · linear_combination ((x 2 : ℂ)) * e + (-(n 1 : ℂ) ^ 2 * x 2 + 2 * n 1 * n 2 * x 1) * I_sq

theorem sg_anti (n x : Spatial) : sg n * sg x + sg x * sg n = ((2 * ⟪n, x⟫_ℝ : ℝ) : ℂ) • 1 := by
  rw [inner3]
  ext i j; fin_cases i <;> fin_cases j <;> simp [sg, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (-2 * (n 1 : ℂ) * x 1) * I_sq
  · ring
  · ring
  · linear_combination (-2 * (n 1 : ℂ) * x 1) * I_sq

theorem sg_add (x y : Spatial) : sg (x + y) = sg x + sg y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sg] <;> ring

theorem sg_smul (c : ℝ) (y : Spatial) : sg (c • y) = (c : ℂ) • sg y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sg] <;> ring

/-- The momentum with lower components `k`. -/
def up (k : FourMomentum) : E4 := (WithLp.equiv 2 _).symm (Fin.cons k.1 fun i => -k.2 i)

theorem low_up (k) : lowMomentum (up k) = k := by
  refine Prod.ext rfl ?_
  ext i; simp [lowMomentum, splitPosition, up]

theorem low_ext {q : E4} {k : FourMomentum} (h : mink q = (k.1 : ℂ) • 1 - sg k.2) : lowMomentum q = k := by
  rw [← low_up k]
  congr 1
  apply mink_inj
  rw [h, mink_split, sub_eq_add_neg, ← sg_neg]
  congr 2

/-! ### Rotations -/

/-- `R` acts as `± A · A*`, with the sign of its determinant. -/
def Cov (R : Spatial ≃ₗᵢ[ℝ] Spatial) : Prop := ∃ (ε : ℝ) (A : SL2), A.1 * A.1ᴴ = 1 ∧
  LinearMap.det (R.toLinearEquiv : Spatial →ₗ[ℝ] Spatial) = ε ∧ ∀ x, sg (R x) = (ε : ℂ) • (A.1 * sg x * A.1ᴴ)

theorem cov_one : Cov 1 := ⟨1, 1, by simp, by exact LinearMap.det_id, fun x => by simp⟩

theorem cov_mul {R S} (a : Cov R) (b : Cov S) : Cov (R * S) := by
  obtain ⟨ε, A, u, d, h⟩ := a
  obtain ⟨ε', A', u', d', h'⟩ := b
  refine ⟨ε * ε', A * A', ?_, ?_, fun x => ?_⟩
  · rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A'.1, u',
      Matrix.one_mul, u]
  · rw [← d, ← d', ← LinearMap.det_comp]; rfl
  · change sg (R (S x)) = _
    rw [h, h', Matrix.SpecialLinearGroup.coe_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, ofReal_mul]

theorem cov_refl (v : Spatial) : Cov (Submodule.reflection (ℝ ∙ v)ᗮ) := by
  by_cases v0 : v = 0
  · subst v0
    have : Submodule.reflection (ℝ ∙ (0 : Spatial))ᗮ = 1 := by
      ext1 x
      rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]; simp
    rw [this]; exact cov_one
  have n0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr v0
  let n : Spatial := ‖v‖⁻¹ • v
  have hn : ‖n‖ = 1 := by simp [n, norm_smul, n0]
  have R (x) : Submodule.reflection (ℝ ∙ v)ᗮ x = x - (2 * ⟪n, x⟫_ℝ) • n := by
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    simp only [n, real_inner_smul_left, smul_smul, two_smul, RCLike.ofReal_real_eq_id, id]
    match_scalars <;> field_simp <;> ring
  have dt : (I • sg n).det = 1 := by rw [Matrix.det_smul, sg_det hn]; simp
  have hh : (I • sg n)ᴴ = (-I) • sg n := by rw [Matrix.conjTranspose_smul, sg_herm]; simp
  refine ⟨-1, ⟨I • sg n, dt⟩, ?_, ?_, fun x => ?_⟩
  · change I • sg n * (I • sg n)ᴴ = 1
    rw [hh, Matrix.smul_mul, Matrix.mul_smul, sg_sq hn, smul_smul]; simp
  · let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
    have e := real_inner_self_eq_norm_sq n
    rw [hn, inner3] at e
    have en (i j) : LinearMap.toMatrix b b ((Submodule.reflection (ℝ ∙ v)ᗮ).toLinearEquiv : Spatial →ₗ[ℝ] Spatial) i j =
        (if i = j then 1 else 0) - 2 * n j * n i := by
      rw [LinearMap.toMatrix_apply]
      change (Submodule.reflection (ℝ ∙ v)ᗮ (b j)) i = _
      rw [R]
      simp [b, PiLp.single_apply, PiLp.inner_apply]
    simp only [en]
    simp
    linear_combination -2 * e
  · change _ = _ • (I • sg n * sg x * (I • sg n)ᴴ)
    rw [R, sg_refl hn, hh]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp

theorem cov_all (R : Spatial ≃ₗᵢ[ℝ] Spatial) : Cov R := by
  obtain ⟨l, -, rfl⟩ := R.reflections_generate_dim
  induction l with
  | nil => exact cov_one
  | cons v l ih => rw [List.map_cons, List.prod_cons]; exact cov_mul (cov_refl v) ih

end LorentzCover

open Ward GoT.Lorentz XuGap LorentzCover

/-- **T3a.** -/
theorem LorentzCover : Ward.LorentzCover := by
  refine ⟨fun R hR => ?_, fun n hn u hu => ?_⟩
  · obtain ⟨ε, A, un, d, h⟩ := cov_all R
    have : ε = 1 := by
      rw [← d, ← LinearEquiv.coe_det, hR]; rfl
    subst this
    refine ⟨A, fun p => low_ext ?_⟩
    rw [mink_lorentz, mink_split]
    simp only [spatialTurn, lowMomentum, map_neg, sg_neg, h, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, un, ofReal_one, one_smul, sub_neg_eq_add]
    rfl
  · let w := √u
    have w0 : 0 < w := Real.sqrt_pos.mpr hu
    have ww : w * w = u := Real.mul_self_sqrt hu.le
    have wc : (w : ℂ) ≠ 0 := by exact_mod_cast w0.ne'
    let α : ℂ := (w + (w : ℂ)⁻¹) / 2
    let β : ℂ := (w - (w : ℂ)⁻¹) / 2
    have ab : α * α - β * β = 1 := by simp only [α, β]; field_simp; ring
    have uc : (u : ℂ) = w * w := by rw [← ofReal_mul, ww]
    have s1 : α * α + β * β = (u + (u : ℂ)⁻¹) / 2 := by rw [uc]; simp only [α, β]; field_simp; ring
    have s2 : 2 * (α * β) = (u - (u : ℂ)⁻¹) / 2 := by rw [uc]; simp only [α, β]; field_simp; ring
    have dt : (α • 1 + β • sg n : M2).det = 1 := by
      have := sg_det hn
      rw [det_fin_two] at this ⊢
      simp [sg] at this ⊢
      linear_combination ab + β ^ 2 * (this + 1)
    have hh : (α • 1 + β • sg n : M2)ᴴ = α • 1 + β • sg n := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, sg_herm]
      simp [α, β]
    refine ⟨⟨_, dt⟩, fun p => low_ext ?_⟩
    rw [mink_lorentz, mink_split]
    change (α • 1 + β • sg n) * _ * (α • 1 + β • sg n : M2)ᴴ = _
    rw [hh]
    set x := (splitPosition p).2 with hx
    have e1 := sg_sq hn
    have e2 := sg_anti n x
    have e3 := sg_refl hn x
    rw [sub_eq_add_neg, ← neg_smul, sg_add, sg_smul] at e3
    simp only [rapidityMap, lowMomentum, ← hx, sg_add, sg_neg, sg_smul, inner_neg_left, real_inner_comm n x]
    change _ = ((( u * ((splitPosition p).1 - -⟪n, x⟫_ℝ) + ((splitPosition p).1 + -⟪n, x⟫_ℝ) / u) / 2 : ℝ) : ℂ) • (1 : M2) - _
    have p0 : (splitPosition p).1 = p 0 := rfl
    rw [p0]
    generalize ⟪n, x⟫_ℝ = l at e2 e3 ⊢
    push_cast at e2 e3 ⊢
    have : (α • 1 + β • sg n) * ((p 0 : ℂ) • 1 + sg x) * (α • 1 + β • sg n : M2) =
        ((α * α) * p 0) • 1 + (2 * (α * β) * p 0) • sg n + (β * β * p 0) • (sg n * sg n) + (α * α) • sg x +
          (α * β) • (sg n * sg x + sg x * sg n) + (β * β) • (sg n * sg x * sg n) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
      module
    have e4 : sg n * sg x * sg n = -(sg x + (-(2 * (l : ℂ))) • sg n) := by rw [e3, neg_neg]
    rw [this, e1, e2, e4]
    have a2 : α * α = ((u + (u : ℂ)⁻¹) / 2 + 1) / 2 := by linear_combination (s1 + ab) / 2
    have b2 : β * β = ((u + (u : ℂ)⁻¹) / 2 - 1) / 2 := by linear_combination (s1 - ab) / 2
    have c2 : α * β = (u - (u : ℂ)⁻¹) / 4 := by linear_combination s2 / 2
    rw [a2, b2, c2]
    module

end GoT.WardProof
