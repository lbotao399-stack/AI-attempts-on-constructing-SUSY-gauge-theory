import XuGap.HookFrame
import XuGap.TimelikeAlgebra

/-!
# The sharp common charge constant on the unit sphere of spinors

The two coefficients must be contracted before taking the operator
norm. The trace relation pays once for both spinor entries.
-/
noncomputable section
open Real
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

theorem unit_ray_sq {u : WeylPair} (h : spinRay u 0 = 1) :
    ‖u 0‖^2 + ‖u 1‖^2 = 1 := by
  rw [Complex.sq_norm,Complex.sq_norm]
  exact h

theorem unit_ray_conj {u : WeylPair} (h : spinRay u 0 = 1) : spinRay (conj u) 0 = 1 := by
  change Complex.normSq (conj (u 0)) + Complex.normSq (conj (u 1)) = 1
  rw [Complex.normSq_conj,Complex.normSq_conj]
  exact h

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {P : ℝ → H →L[ℂ] H} (G : Superalgebra D)
    (r : EnergyCut (G.P 0) P) {E : ℝ} {u : WeylPair}

theorem spinEval_square (hu : spinRay u 0 = 1) (A : Fin 2 → H →L[ℂ] H) (x : H) :
    ‖spinEval u A x‖^2 ≤ ‖A 0 x‖^2 + ‖A 1 x‖^2 := by
  rw [spinEval,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  rw [norm_smul,norm_smul]
  have h := unit_ray_sq hu
  calc
    _ ≤ (‖u 0‖^2 + ‖u 1‖^2) * (‖A 0 x‖^2 + ‖A 1 x‖^2) := by
      linarith only [sq_nonneg (‖u 0‖ * ‖A 1 x‖ - ‖u 1‖ * ‖A 0 x‖)]
    _ = _ := by rw [h,one_mul]

theorem Superalgebra.four_cost (he : 0 ≤ E) (x : H) :
    (‖G.bandQ r 0 E x‖^2 + ‖G.bandQ r 1 E x‖^2) +
    (‖G.bandBar r 0 E x‖^2 + ‖G.bandBar r 1 E x‖^2) ≤ (2 * √E * ‖x‖)^2 := by
  let y := r.core he x
  have e := G.charge_cost y
  rw [Fin.sum_univ_two] at e
  have h₁ := (Complex.re_le_norm ⟪y,G.P 0 y⟫_ℂ).trans (norm_inner_le_norm y _)
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left
    (r.low E he y (r.core_fixed he x)) (norm_nonneg _))
  have h₃ : 4 * (‖y‖ * (E * ‖y‖)) = (2 * √E * ‖y‖)^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt he]
    ring
  simp only [bandQ,bandBar,dif_pos he]
  change (‖G.Q 0 y‖^2 + ‖G.Q 1 y‖^2) + (‖G.bar 0 y‖^2 + ‖G.bar 1 y‖^2) ≤ _
  refine le_trans (b := (2 * √E * ‖y‖)^2) ?_
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (r.core_contract he x) (by positivity)) 2)
  rw [← h₃]
  linarith only [e,h₂]

def Superalgebra.rayQ (u : WeylPair) (E : ℝ) : H →L[ℂ] H :=
  spinEval u fun i => G.bandQ r i E

def Superalgebra.rayBar (u : WeylPair) (E : ℝ) : H →L[ℂ] H :=
  spinEval u fun i => G.bandBar r i E

theorem Superalgebra.unit_cost (he : 0 ≤ E) (hu : spinRay u 0 = 1) :
    ‖G.rayQ r u E‖ ≤ 2 * √E ∧ ‖G.rayBar r u E‖ ≤ 2 * √E := by
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    apply le_of_sq_le_sq _ (by positivity)
    exact (spinEval_square hu _ x).trans
      ((le_add_of_nonneg_right (by positivity)).trans (G.four_cost r he x))
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    apply le_of_sq_le_sq _ (by positivity)
    exact (spinEval_square hu _ x).trans
      ((le_add_of_nonneg_left (by positivity)).trans (G.four_cost r he x))

#print axioms XuGap.unit_ray_sq
#print axioms XuGap.unit_ray_conj
#print axioms XuGap.spinEval_square
#print axioms XuGap.Superalgebra.four_cost
#print axioms XuGap.Superalgebra.unit_cost
end XuGap
