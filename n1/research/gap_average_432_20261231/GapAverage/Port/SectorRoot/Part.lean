import GapAverage.Port.SectorExpansion
import LatticeDag.SectorNodes
import WardLib.FormOperator

/-! # The scalar product over a set of sectors

The part of the scalar product of words over a set `E` of sectors is bounded by the scalar product of the mixture (`part_bound`). So it is a bounded operator
(`exists_part`). -/

noncomputable section

open scoped ContDiff ComplexConjugate InnerProductSpace

open MeasureTheory GoT GoT.Theory GoT.PoincareRep LatticeGap LatticeDag.Sectors

namespace SectorRoot

variable {T : Theory} {D : Decomposition T}

/-- The part of the scalar product over `E`. -/
def part (D : Decomposition T) (E : Set D.Λ) (Y X : Combo T) : ℂ :=
  ∫ a in E, ⟪(vec (D.F a) Y : (D.F a).H), (vec (D.F a) X : (D.F a).H)⟫_ℂ ∂D.μ

theorem part_bound (hT : Fields T) (hD : Averages D) (hF : ∀ᵐ a ∂D.μ, Fields (D.F a).theory) (E : Set D.Λ) {X Y : Combo T} (hX : X ∈ cpt T) (hY : Y ∈ cpt T) :
    ‖part D E Y X‖ ≤ ‖(vec (whole T) Y : (whole T).H)‖ * ‖(vec (whole T) X : (whole T).H)‖ := by
  obtain ⟨iY, eY⟩ := average_sq hT hD hF hY
  obtain ⟨iX, eX⟩ := average_sq hT hD hF hX
  have k := sqrt_opt (B := 1) (x := ‖part D E Y X‖) (sq_nonneg ‖(vec (whole T) Y : (whole T).H)‖) (sq_nonneg ‖(vec (whole T) X : (whole T).H)‖) zero_le_one
    fun t t0 => by
      have t0' : (0 : ℝ) < t := by exact_mod_cast t0
      have i := ((iY.const_mul (t : ℝ)).add (iX.const_mul (t : ℝ)⁻¹)).div_const 2
      have p (a) : 0 ≤ ((t : ℝ) * ‖(vec (D.F a) Y : (D.F a).H)‖ ^ 2 + (t : ℝ)⁻¹ * ‖(vec (D.F a) X : (D.F a).H)‖ ^ 2) / 2 := by positivity
      rw [one_mul, ← eY, ← eX, ← integral_const_mul, ← integral_const_mul, ← integral_add (iY.const_mul _) (iX.const_mul _), ← integral_div]
      refine le_trans ?_ (setIntegral_le_integral (s := E) i (Filter.Eventually.of_forall p))
      refine norm_integral_le_of_norm_le i.integrableOn (Filter.Eventually.of_forall fun a => ?_)
      refine (norm_inner_le_norm _ _).trans ?_
      set y := ‖(vec (D.F a) Y : (D.F a).H)‖
      set x := ‖(vec (D.F a) X : (D.F a).H)‖
      have s := Real.sq_sqrt t0'.le
      have s0 : 0 < √(t : ℝ) := Real.sqrt_pos.mpr t0'
      have e : (t : ℝ) * y ^ 2 + (t : ℝ)⁻¹ * x ^ 2 - 2 * (y * x) = (√(t : ℝ) * y - (√(t : ℝ))⁻¹ * x) ^ 2 := by
        rw [sub_sq, mul_pow, mul_pow, inv_pow, s]; field_simp; ring
      have := sq_nonneg (√(t : ℝ) * y - (√(t : ℝ))⁻¹ * x)
      change y * x ≤ ((t : ℝ) * y ^ 2 + (t : ℝ)⁻¹ * x ^ 2) / 2
      linarith
  rwa [one_mul, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at k

/-- The vector of a combination of words, as a linear map. -/
def toH (T : Theory) : cpt T →ₗ[ℂ] T.H := T.U.smooth.subtype ∘ₗ vec (whole T) ∘ₗ (cpt T).subtype

theorem toH_apply (X : cpt T) : toH T X = (vec (whole T) (X : Combo T) : T.H) := rfl

section

variable (hT : Fields T) (hD : Averages D) (hF : ∀ᵐ a ∂D.μ, Fields (D.F a).theory) (E : Set D.Λ)

include hT hD hF

theorem part_add_left {X Y Y' : Combo T} (hX : X ∈ cpt T) (hY : Y ∈ cpt T) (hY' : Y' ∈ cpt T) : part D E (Y + Y') X = part D E Y X + part D E Y' X := by
  simp only [part, map_add, Submodule.coe_add, inner_add_left]
  exact integral_add (average hT hD hF hX hY).1.integrableOn (average hT hD hF hX hY').1.integrableOn

theorem part_add_right {X X' Y : Combo T} (hX : X ∈ cpt T) (hX' : X' ∈ cpt T) (hY : Y ∈ cpt T) : part D E Y (X + X') = part D E Y X + part D E Y X' := by
  simp only [part, map_add, Submodule.coe_add, inner_add_right]
  exact integral_add (average hT hD hF hX hY).1.integrableOn (average hT hD hF hX' hY).1.integrableOn

end

theorem part_smul_left (E : Set D.Λ) (c : ℂ) (X Y : Combo T) : part D E (c • Y) X = conj c * part D E Y X := by
  simp only [part, map_smul, Submodule.coe_smul, inner_smul_left]
  exact integral_const_mul _ _

theorem part_smul_right (E : Set D.Λ) (c : ℂ) (X Y : Combo T) : part D E Y (c • X) = c * part D E Y X := by
  simp only [part, map_smul, Submodule.coe_smul, inner_smul_right]
  exact integral_const_mul _ _

/-- The form as a sesquilinear map. -/
def partForm (hT : Fields T) (hD : Averages D) (hF : ∀ᵐ a ∂D.μ, Fields (D.F a).theory) (E : Set D.Λ) : cpt T →ₗ⋆[ℂ] cpt T →ₗ[ℂ] ℂ where
  toFun Y :=
    { toFun := fun X => part D E Y X
      map_add' := fun X X' => part_add_right hT hD hF E X.2 X'.2 Y.2
      map_smul' := fun c X => part_smul_right E c X Y }
  map_add' Y Y' := LinearMap.ext fun X => part_add_left hT hD hF E X.2 Y.2 Y'.2
  map_smul' c Y := LinearMap.ext fun X => part_smul_left E c X Y

theorem partForm_apply (hT : Fields T) (hD : Averages D) (hF : ∀ᵐ a ∂D.μ, Fields (D.F a).theory) (E : Set D.Λ) (Y X : cpt T) :
    partForm hT hD hF E Y X = part D E Y X := rfl

/-- `WardLib.form_op` for a form on a submodule. -/
theorem form_on {C H : Type} [AddCommGroup C] [Module ℂ C] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (S : Submodule ℂ C)
    (G : S →ₗ[ℂ] H) (B : S →ₗ⋆[ℂ] S →ₗ[ℂ] ℂ) (b : ∀ Y X, ‖B Y X‖ ≤ 1 * ‖G Y‖ * ‖G X‖) : ∃ A : H →L[ℂ] H, ∀ Y X, B Y X = ⟪G Y, A (G X)⟫_ℂ := by
  obtain ⟨A, -, h⟩ := WardLib.form_op G B zero_le_one b
  exact ⟨A, h⟩

/-- The operator of the form. -/
theorem exists_part (hT : Fields T) (hD : Averages D) (hF : ∀ᵐ a ∂D.μ, Fields (D.F a).theory) (E : Set D.Λ) :
    ∃ A : T.H →L[ℂ] T.H, ∀ Y ∈ cpt T, ∀ X ∈ cpt T, ⟪(vec (whole T) Y : T.H), A (vec (whole T) X : T.H)⟫_ℂ = part D E Y X := by
  have b (Y X : cpt T) : ‖partForm hT hD hF E Y X‖ ≤ 1 * ‖toH T Y‖ * ‖toH T X‖ := by
    rw [partForm_apply, one_mul, toH_apply, toH_apply]
    exact part_bound hT hD hF E X.2 Y.2
  obtain ⟨A, h⟩ := form_on (cpt T) (toH T) (partForm hT hD hF E) b
  refine ⟨A, fun Y hY X hX => ?_⟩
  have := h ⟨Y, hY⟩ ⟨X, hX⟩
  rw [partForm_apply, toH_apply, toH_apply] at this
  exact this.symm

end SectorRoot
