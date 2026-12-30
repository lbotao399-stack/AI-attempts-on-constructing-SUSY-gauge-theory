import FdHeatClaim
import ChVHeat
import GoT.Proof.CalculusLaws

/-!
# The Fourier exponent and its heat-regularized first derivative
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue ChiralValues
namespace FieldReconstruction
variable {T : Theory}

open GoT.CalculusLaws

def phase (x p : E4) : ℂ :=
  Complex.I * ((x 0 * p 0 - ∑ i : Fin 3, x i.succ * p i.succ : ℝ) : ℂ)

def slope (t : ℝ) (x : E4) : E4 → ℂ :=
  forwardCone.indicator fun p => phase x p * heat t p

theorem phase_le (x : E4) {p : E4} (h : p ∈ forwardCone) :
    ‖phase x p‖ ≤ 4 * ‖x‖ * p 0 := by
  have b (i : Fin 4) : |x i * p i| ≤ ‖x‖ * p 0 := by
    rw [abs_mul]
    exact mul_le_mul (PiLp.norm_apply_le x i) (Band.abs_le_of_cone h i)
      (abs_nonneg _) (norm_nonneg _)
  have j := (Finset.abs_sum_le_sum_abs (fun i : Fin 3 => x i.succ * p i.succ)
    Finset.univ).trans (Finset.sum_le_sum fun i _ => b i.succ)
  rw [phase,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (abs_sub _ _).trans ((add_le_add (b 0) j).trans ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  linarith

theorem damped {t : ℝ} (h : 0 < t) {p : E4} (k : p ∈ forwardCone) :
    p 0 * ‖heat t p‖ ≤ t⁻¹ := by
  rw [heat,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,max_eq_left k.1,
    neg_mul,Real.exp_neg,← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  rw [le_inv_mul_iff₀ h]
  linarith [Real.add_one_le_exp (t * p 0)]

theorem phase_heat {t : ℝ} (h : 0 < t) (x : E4) {p : E4} (k : p ∈ forwardCone) :
    ‖phase x p‖ * ‖heat t p‖ ≤ 4 * ‖x‖ * t⁻¹ := by
  refine (mul_le_mul_of_nonneg_right (phase_le x k) (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (damped h k) (by positivity)

theorem slope_bdd {t : ℝ} (h : 0 < t) (x : E4) : BddSymbol (slope t x) := by
  refine ⟨?_,4 * ‖x‖ * t⁻¹,fun p => ?_⟩
  · unfold slope phase heat
    apply Measurable.indicator _ cone_meas
    fun_prop
  · by_cases k : p ∈ forwardCone
    · rw [slope,Set.indicator_of_mem k,norm_mul]
      exact phase_heat h x k
    · rw [slope,Set.indicator_of_not_mem k,norm_zero]
      positivity

#print axioms FieldReconstruction.phase
#print axioms FieldReconstruction.slope
#print axioms FieldReconstruction.phase_le
#print axioms FieldReconstruction.damped
#print axioms FieldReconstruction.phase_heat
#print axioms FieldReconstruction.slope_bdd
end FieldReconstruction
