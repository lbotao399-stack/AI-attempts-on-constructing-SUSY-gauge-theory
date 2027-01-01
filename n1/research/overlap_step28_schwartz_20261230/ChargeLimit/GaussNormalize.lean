import ChargeLimit.GaussBasis

/-! Construct a real linear isomorphism whose columns are normalized and mutually orthogonal for the actual positive Hessian. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Asymptotic

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open LocalHaar (Space put get)
open Chart (diag hessian)
variable {x : Links E} {u : Space E} {A q : Links E → ℝ} {a t M : ℝ}

namespace Gaussian
open Module LinearMap.BilinForm
open LocalHaar (Space)

lemma scaled_unit {a : ℝ} (ha : 0 < a) : (Real.sqrt a)⁻¹ * ((Real.sqrt a)⁻¹ * a) = 1 := by
  rw [← mul_assoc,← pow_two,inv_pow,Real.sq_sqrt ha.le,inv_mul_cancel₀ ha.ne']

theorem normalize (P : Phase A) :
    ∃ T : Space E ≃ₗ[ℝ] Space E, ∀ i j : Axis E,
      bilinear A (T (basis E i)) (T (basis E j)) = if i = j then 1 else 0 := by
  obtain ⟨b,hb⟩ := exists_orthogonal_basis (symmetric P)
  let e : Axis E ≃ Fin (finrank ℝ (Space E)) := Fintype.equivFinOfCardEq (by
    change Fintype.card (Axis E) = dim E
    rw [dimension]
    simp [Axis])
  let w := fun i => Units.mk0 (Real.sqrt (bilinear A (b i) (b i)))⁻¹
    (inv_ne_zero (Real.sqrt_pos.mpr (positive P (b.ne_zero i))).ne')
  refine ⟨(basis E).equiv (b.unitsSMul w) e,fun i j => ?_⟩
  rw [Basis.equiv_apply,Basis.equiv_apply,Basis.unitsSMul_apply,Basis.unitsSMul_apply,
    Units.smul_def,Units.smul_def,map_smul (bilinear A),LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl]
    exact scaled_unit (positive P (b.ne_zero _))
  have hz : bilinear A (b (e i)) (b (e j)) = 0 := hb (e.injective.ne h)
  rw [if_neg h,hz,mul_zero,mul_zero]

end Gaussian

end ChargeLimit.Asymptotic
