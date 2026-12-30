import TargetReconstruction.ConeFromCharges.Character
import TargetReconstruction.ConeFromCharges.Exponent
import TargetReconstruction.ConeFromCharges.Energy
import TargetReconstruction.ConeFromCharges.Algebra

/-!
# The supersymmetry algebra gives the forward cone

A smeared translation that is not zero is seen by a character of the commutative algebra of the translations. The character is given by a point
of momentum space, and the algebra of the charges puts this point into the closed forward cone.
-/

set_option linter.unusedSectionVars false

namespace TargetReconstruction.Cone
open MeasureTheory Filter Complex Paper
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {U : Space → H ≃ₗᵢ[ℂ] H}

/-- The direction in momentum space that belongs to the spinor `(x + i y, s)`. -/
def dir (x y s : ℝ) : Space :=
  (2 * x * s) • unit 0 + (-(2 * y * s)) • unit 1 + (x ^ 2 + y ^ 2 - s ^ 2) • unit 2 + (x ^ 2 + y ^ 2 + s ^ 2) • unit 3

theorem dir_sum (e : Fin 4 → ℝ) (x y s : ℝ) : ∑ μ, dir x y s μ * e μ =
    2 * x * s * e 0 - 2 * y * s * e 1 + (x ^ 2 + y ^ 2 - s ^ 2) * e 2 + (x ^ 2 + y ^ 2 + s ^ 2) * e 3 := by
  simp [Fin.sum_univ_four, dir, unit]
  ring

theorem gen_dir (h : Rep U) {ψ : H} {d : Fin 4 → H} (hd : ∀ μ, Gen U (unit μ) ψ (d μ)) (x y s : ℝ) :
    Gen U (dir x y s) ψ ((2 * x * s) • d 0 + (-(2 * y * s)) • d 1 + (x ^ 2 + y ^ 2 - s ^ 2) • d 2 + (x ^ 2 + y ^ 2 + s ^ 2) • d 3) :=
  Gen.add h (Gen.add h (Gen.add h ((hd 0).smul _) ((hd 1).smul _)) ((hd 2).smul _)) ((hd 3).smul _)

theorem inner_real_smul (ψ x : H) (r : ℝ) : ⟪ψ, -I • r • x⟫_ℂ = r * ⟪ψ, -I • x⟫_ℂ := by
  rw [smul_comm, ← Complex.coe_smul r, inner_smul_right]

/-- If a character of modulus one has a nonnegative averaged momentum for every length, its exponent is nonnegative. -/
theorem nonneg_of_average {β : ℝ}
    (h : ∀ s : ℝ, 0 ≤ s → 0 ≤ (conj (∫ t in (0:ℝ)..s, exp ((t * β : ℝ) * I)) * (-I * (exp ((s * β : ℝ) * I) - 1))).re) : 0 ≤ β := by
  by_contra! hβ
  have hc : (β : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hβ.ne) I_ne_zero
  have hs : Real.pi / (-β) * β = -Real.pi := by
    have := hβ.ne
    field_simp
  have k := h (Real.pi / (-β)) (div_nonneg Real.pi_pos.le (by linarith))
  have e : exp ((Real.pi / (-β) * β : ℝ) * I) = -1 := by
    rw [hs, ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have i : ∫ t in (0:ℝ)..(Real.pi / (-β)), exp ((t * β : ℝ) * I) = (2 / β : ℝ) * I := by
    have g : (fun t : ℝ => exp ((t * β : ℝ) * I)) = fun t : ℝ => exp ((β : ℂ) * I * t) := by
      funext t
      congr 1
      push_cast
      ring
    have e' : exp ((β : ℂ) * I * ((Real.pi / (-β) : ℝ) : ℂ)) = -1 := by
      rw [← e]
      congr 1
      push_cast
      ring
    rw [g, integral_exp_mul_complex hc, e', ofReal_zero, mul_zero, Complex.exp_zero, div_eq_iff hc]
    have hβ' : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne
    push_cast
    field_simp
    rw [I_sq]
    norm_num
  have v : conj (((2 / β : ℝ) : ℂ) * I) * (-I * (-1 - 1)) = ((4 / β : ℝ) : ℂ) := by
    rw [map_mul, conj_ofReal, conj_I]
    push_cast
    linear_combination (-(4 / (β : ℂ))) * I_sq
  rw [e, i, v, ofReal_re] at k
  exact absurd k (not_le.2 (div_neg_of_pos_of_neg (by norm_num) hβ))

/-- A character of the translations has a nonnegative momentum in every direction in which the momentum is nonnegative. -/
theorem exponent_nonneg (h : Rep U) (χ : alg U →ₐ[ℂ] ℂ) {f : Space → ℂ} (hf : Integrable f)
    (h0 : χ ⟨op h hf continuous_id, op_mem h hf continuous_id⟩ ≠ 0) {e : Fin 4 → ℝ}
    (he : ∀ a, value χ a = exp ((∑ μ, a μ * e μ : ℝ) * I)) (b : Space)
    (hb : ∀ s : ℝ, 0 ≤ s → ∀ ψ, 0 ≤ (⟪avg h b s ψ, -I • (U (s • b) ψ - ψ)⟫_ℂ).re) : 0 ≤ ∑ μ, b μ * e μ := by
  refine nonneg_of_average fun s hs => ?_
  have line : ∀ t : ℝ, value χ (t • b) = exp ((t * ∑ μ, b μ * e μ : ℝ) * I) := by
    intro t
    rw [he, Finset.mul_sum]
    congr 3
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [PiLp.smul_apply, smul_eq_mul, mul_assoc]
  let Y : alg U := ⟨avg h b s, op_mem h _ _⟩
  let V : alg U := ⟨tr U (s • b), tr_mem _⟩
  have hY : χ Y = ∫ t in (0:ℝ)..s, exp ((t * ∑ μ, b μ * e μ : ℝ) * I) := by
    have c := mul_right_cancel₀ h0 (char_op h χ hf (integrable_one s) (continuous_line b))
    rw [intervalIntegral.integral_of_le hs]
    refine c.trans ?_
    congr 1
    funext t
    rw [one_mul]
    exact line t
  have p := re_char_nonneg χ (star Y * ((-I) • (V - 1))) fun ψ => by
    change 0 ≤ (⟪ψ, star (avg h b s) (-I • (U (s • b) ψ - ψ))⟫_ℂ).re
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    exact hb s hs ψ
  rw [map_mul, char_star, map_smul, map_sub, map_one, hY, smul_eq_mul] at p
  have hV : χ V = exp ((s * ∑ μ, b μ * e μ : ℝ) * I) := line s
  rw [hV] at p
  exact p

end
end TargetReconstruction.Cone

namespace TargetReconstruction
open MeasureTheory Complex Paper Cone
open scoped InnerProductSpace

/-- The supersymmetry algebra puts the momenta into the closed forward cone. -/
theorem coneFromCharges : ConeFromCharges := by
  intro H _ _ _ U D Q Qstar h0 hadd hcont hD hinv hdiff halg f hf ψ
  have h : Rep U := ⟨h0, hadd, hcont⟩
  have hi : Integrable (fun a : Space => f a) := f.integrable
  let T : alg U := ⟨op h hi continuous_id, op_mem h hi continuous_id⟩
  by_cases hT : T = 0
  · exact DFunLike.congr_fun (congrArg Subtype.val hT) ψ
  exfalso
  obtain ⟨χ, hχ⟩ := exists_char h T hT
  obtain ⟨e, he⟩ := space_char (continuous_value h χ hi hχ) (value_add h χ) (norm_value h χ)
  let d : H → Fin 4 → H := fun φ μ => deriv (fun t : ℝ => U (t • EuclideanSpace.single μ 1) φ) 0
  have hd : ∀ φ ∈ D, ∀ μ, Gen U (unit μ) φ (d φ μ) := fun φ hφ μ => (hdiff μ φ hφ).hasDerivAt
  have pos : ∀ x y s : ℝ, 0 ≤ ∑ μ, dir x y s μ * e μ := by
    intro x y s
    refine exponent_nonneg h χ hi hχ he _ fun r hr φ =>
      avg_nonneg h D hD hinv _ (fun φ hφ z hz => ?_) (fun φ hφ => ⟨_, gen_dir h (hd φ hφ) x y s⟩) hr φ
    have u : z = _ := HasDerivAt.unique hz (gen_dir h (hd φ hφ) x y s)
    have k := form_nonneg (fun μ => ⟪φ, -I • d φ μ⟫_ℂ) (fun α => Qstar α ⟨φ, hφ⟩) (fun α => Q α ⟨φ, hφ⟩)
      (fun α β => halg α β ⟨φ, hφ⟩ ⟨φ, hφ⟩) x y s
    rw [u, smul_add, smul_add, smul_add, inner_add_right, inner_add_right, inner_add_right, inner_real_smul, inner_real_smul,
      inner_real_smul, inner_real_smul]
    convert k using 2
    push_cast
    ring
  obtain ⟨c3, c⟩ := cone_real fun x y s => (dir_sum e x y s) ▸ pos x y s
  let p : Space := !₂[-e 0, -e 1, -e 2, e 3]
  have hp : ∀ a : Space, lorentzForm p a = ∑ μ, a μ * e μ := by
    intro a
    simp [lorentzForm, metric, Fin.sum_univ_four, p]
    ring
  have hpp : 0 ≤ lorentzForm p p := by
    rw [hp]
    simp [Fin.sum_univ_four, p]
    nlinarith
  have z := hf p (by simpa [p] using c3) hpp
  have v := mul_right_cancel₀ hχ (char_op h χ hi hi continuous_id)
  refine hχ (v.trans (Eq.trans ?_ z))
  congr 1
  funext a
  rw [mul_comm, hp]
  congr 1
  refine (he a).trans ?_
  rw [mul_comm]

end TargetReconstruction
