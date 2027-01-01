import ChargeLimit.FSKernels

/-! Uniform summable error after one subtraction and the radial bound needed at physical scales. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FiniteScreen

open Annulus (axis index cell boxes lead)
open Screening (mesh mesh_pos)
open Propagator (label momentum)
open VectorLoop (unitDir)
open Infrared (curve rad ratio omega)
variable {i j : Fin 4} {r s t h C D : ℝ} {x y u v : Space}
variable {N : ℕ+} {k : Lattice N}

lemma summable_bound (e : i ≠ j) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {N : ℕ+}, 4 ≤ N.val → ∀ k : Lattice N,
    |discrete i j (rad k) (index k) - lead i j (index k)| ≤ C*(1/‖index k‖^5) := by
  obtain ⟨A,hA,a⟩ := remainder i j
  obtain ⟨B,hB,b⟩ := remainder i i
  refine ⟨A+B,by positivity,?_⟩
  intro N n k
  have ha := a (Infrared.ratio_pos k).le (Infrared.allowed n k j)
  have hb := b (Infrared.ratio_pos k).le (Infrared.allowed n k i)
  rw [lattice_split k e,abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ha hb))
    (sq_nonneg _)).trans_eq ?_
  rw [Infrared.ratio]
  simp only [div_eq_mul_inv,← inv_pow]
  ring

lemma radial_bound (i j : Fin 4) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {N : ℕ+}, 4 ≤ N.val → ∀ k : Lattice N,
    |correction i j (rad k) (index k)| ≤ C * mesh N / ‖index k‖^3 := by
  obtain ⟨A,hA,a⟩ := variation i j
  obtain ⟨B,hB,b⟩ := variation i i
  refine ⟨A+B,by positivity,?_⟩
  intro N n k
  have ht : |(0:ℝ)| ≤ ratio k := by simpa using (Infrared.ratio_pos k).le
  have ha := a (Infrared.allowed n k j 0 ht)
  have hb := b (Infrared.allowed n k i 0 ht)
  rw [correction,angular,angular,sub_sub_sub_comm,abs_mul,abs_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ha hb)) (by positivity)).trans_eq
  have hx := Infrared.size_pos k
  rw [Infrared.rad]
  field_simp

end ChargeLimit.FiniteScreen
