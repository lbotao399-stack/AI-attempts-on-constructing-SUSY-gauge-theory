import SelectedSector.AxialFlux

/-! Take the trace over both spin components and the sum of all four current directions. Keep the factor 1/2 in the original coefficient. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open GoT LatticeGap LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr} {i N : ℕ}

variable (U : Fin 4 → TimeCurrent D) {C b : ℝ}

def currentWeights (C : ℝ) : Prop :=
  ∀ ν α, (∑ j, ‖(U ν).coeff α j‖) ≤ C

theorem flux_norm (ν : Fin 4) (α : Fin 2) (j : Fin (U ν).count) (k : Fin (U 0).count) :
    ‖fluxCoefficient U ν α j k‖ = ‖(U ν).coeff α j‖ * ‖(U 0).coeff α k‖ / 2 := by
  unfold fluxCoefficient
  split <;> simp [norm_mul,norm_div]

theorem flux_weights (bound : currentWeights U C) :
    (∑ α, ∑ ν, ∑ j, ∑ k, ‖fluxCoefficient U ν α j k‖) ≤ 4*C^2 := by
  have h (α : Fin 2) (ν : Fin 4) :
      (∑ j, ∑ k, ‖fluxCoefficient U ν α j k‖) ≤ C*C/2 := by
    simp_rw [flux_norm,←Finset.sum_div,←Finset.mul_sum,←Finset.sum_mul]
    have hn : 0 ≤ C := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (bound 0 α)
    exact div_le_div_of_nonneg_right (mul_le_mul (bound ν α) (bound 0 α)
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) hn) (by norm_num)
  refine (Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun ν _ => h α ν).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  linarith

theorem flux_upper (bound : currentWeights U C) (q : FluxTest)
    (v : Word → ℂ) (hb : 0 ≤ b)
    (h : ∀ α ν j k, ‖v (fluxWord U q ν α j k)‖ ≤ b) :
    |readFlux U q v| ≤ 4*C^2*b := by
  refine (Complex.abs_re_le_norm _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (flux_weights U bound) hb)
  simp_rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h α ν j k) (norm_nonneg _)

#print axioms XuGap.SelectedSector.currentWeights
#print axioms XuGap.SelectedSector.flux_norm
#print axioms XuGap.SelectedSector.flux_weights
#print axioms XuGap.SelectedSector.flux_upper
end XuGap.SelectedSector
