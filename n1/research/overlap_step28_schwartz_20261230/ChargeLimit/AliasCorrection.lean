import ChargeLimit.AliasCost

/-! Finite-spacing correction for switching to the actual constrained denominator. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.AxialSchur

open Whitney (Sites Scalar Edges Bit root node lo hi hi_ne lo_ne hi_self lo_self
  mass dot diff back lap curl wilson down energy schur)
variable {N : ℕ+} {i j k l d : Fin 4} {x y : Sites N} {b : Bit}
variable {f g : Scalar N} {t s u r : ℝ}
variable {A B : Edges N} {V : Edges (N*2)}
open Screening (shape tone rootOf mesh wilsonCost)
variable {cut : Lattice N}

lemma frequency_le (N : ℕ+) : frequency N ≤ (2*Real.pi)^2 / (N.val:ℝ)^2 := by
  rw [frequency,← Screening.root_sq,Complex.normSq_eq_norm_sq,← div_pow]
  change ‖rootOf N - 1‖^2 ≤ mesh N ^ 2
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [rootOf,Screening.phaseOf,mul_comm]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (by rw [Real.norm_of_nonneg (Screening.mesh_pos N).le])

def errorScale := 23/96 * (2*Real.pi)^2

lemma scale_pos : 0 < errorScale := by unfold errorScale; positivity

theorem correction (n : 1 < N.val) (e : i ≠ j) :
    wilsonCost N / HardStep.schurCost i j N = 1 + loss (frequency N) ∧
    0 < loss (frequency N) ∧ loss (frequency N) ≤ errorScale / (N.val:ℝ)^2 := by
  have hv : 0 < frequency N := Screening.lattice_pos n
  refine ⟨?_,loss_pos hv,?_⟩
  · rw [physical n e,div_mul_eq_div_div_swap,div_self (Screening.cost_pos n).ne',ratio,one_div,inv_inv]
  · exact (loss_le hv).trans ((mul_le_mul_of_nonneg_left (frequency_le N)
      (by norm_num : (0:ℝ) ≤ 23/96)).trans_eq (by rw [errorScale,mul_div_assoc]))

lemma defect (ht : 0 < t) :
    23/96 * t - loss t = (6/(32*(32+t)) + 5/(96*(96+t))) * t^2 := by
  rw [loss]
  field_simp
  ring

end ChargeLimit.AxialSchur
