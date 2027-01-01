import ChargeLimit.IRPoint

/-! Summation of the exact-grid error. A bounded remainder after the logarithm is removed. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Infrared

open Matrix
open Dispersion (Spin Momentum Phase phase defect sine mass energy)
open Screening (offset spin prod)
variable {i j : Fin 4} {r s t : ℝ} {u v : Space}
open Annulus (axis index)
open Screening (mesh mesh_pos)
open Propagator (momentum)
variable {N : ℕ+} {k : Lattice N}

lemma error_sum (N : ℕ+) :
    ∑ k : Lattice N, (mesh N * (1/‖index k‖^3) + 1/‖index k‖^5) ≤
    64 * Real.pi^3 + 96 * Real.pi^2 := by
  have hn : (N.val:ℝ) ≠ 0 := by exact_mod_cast N.pos.ne'
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  refine add_le_add ((mul_le_mul_of_nonneg_left (Annulus.third N) (mesh_pos N).le).trans_eq ?_)
    (Annulus.fifth N)
  rw [mesh]
  field_simp
  ring

theorem replacement (e : i ≠ j) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {N : ℕ+}, 4 ≤ N.val → ∀ cut : Lattice N,
    |mesh N ^ 2 * Screening.vacuum cut i j - ∑ k : Lattice N, Annulus.lead i j (index k)| ≤ K := by
  obtain ⟨C,hC,h⟩ := term_bound e
  refine ⟨C * (64 * Real.pi^3 + 96 * Real.pi^2),by positivity,?_⟩
  intro N n cut
  rw [Screening.discrete (by omega : 1 < N.val),Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (error_sum N) hC)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => h n k

theorem logarithm (e : i ≠ j) : ∃ K : ℝ, 0 < K ∧
    ∀ {N : ℕ+}, 4 ≤ N.val → ∀ cut : Lattice N,
    |mesh N ^ 2 * Screening.vacuum cut i j + Annulus.charge * Real.log N.val| ≤ K := by
  obtain ⟨C,hC,h⟩ := replacement e
  obtain ⟨B,hB,b⟩ := Annulus.logarithm e
  refine ⟨C+B,by positivity,?_⟩
  intro N n cut
  have hc := abs_le.mp (h n cut)
  have hb := abs_le.mp (b N n)
  rw [abs_le]
  constructor <;> linarith only [hc.1,hc.2,hb.1,hb.2]

end ChargeLimit.Infrared
