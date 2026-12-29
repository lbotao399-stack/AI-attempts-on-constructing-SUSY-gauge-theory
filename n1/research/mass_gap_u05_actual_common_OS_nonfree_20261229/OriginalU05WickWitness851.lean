import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
open Matrix Filter Topology
namespace XuGap.NativeSchwartz
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
def originalU05WickDefect851 (B : Matrix (Fin 6) (Fin 6) ℂ) : ℂ :=
    B.trace^3-B.det*(B⁻¹).trace^3
def originalU05WickDiagonal851 (b : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
    Matrix.diagonal (fun i : Fin 6 => if i.val < 2 then b else 1)
theorem originalU05WickDiagonal_formula851 (b : ℂ) (hb : b ≠ 0) :
    originalU05WickDefect851 (originalU05WickDiagonal851 b) =
      (2*b+4)^3-b^2*(2*b⁻¹+4)^3 := by
  have hi : (originalU05WickDiagonal851 b)⁻¹ = originalU05WickDiagonal851 b⁻¹ := by
    apply Matrix.inv_eq_right_inv
    unfold originalU05WickDiagonal851
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i=j
    · subst j
      by_cases h : i.val < 2 <;> simp [Matrix.diagonal,Matrix.one_apply,h,hb]
    · simp [Matrix.diagonal,Matrix.one_apply,hij]
  unfold originalU05WickDefect851
  rw [hi]
  unfold originalU05WickDiagonal851
  rw [Matrix.trace_diagonal,Matrix.det_diagonal,Matrix.trace_diagonal]
  norm_num [Fin.sum_univ_succ,Fin.prod_univ_succ]
  ring
theorem originalU05WickTwoDistances851 :
    originalU05WickDefect851 (originalU05WickDiagonal851 (1/4)) = (-135/8:ℂ) ∧
      originalU05WickDefect851 (originalU05WickDiagonal851 (1/16)) = (-57375/512:ℂ) := by
  rw [originalU05WickDiagonal_formula851 _ (by norm_num),originalU05WickDiagonal_formula851 _ (by norm_num)]
  norm_num
theorem originalU05WickConformalInvariant851 (B : Matrix (Fin 6) (Fin 6) ℂ) (lam : ℂ)
    (htrace : B.trace = lam*(B⁻¹).trace) (hdet : B.det = lam^3) :
    originalU05WickDefect851 B = 0 := by
  unfold originalU05WickDefect851
  rw [htrace,hdet]
  ring
theorem originalU05GenericDetContinuous851 {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (Matrix.det : Matrix n n ℂ → ℂ) :=
  (continuous_id : Continuous (fun x : Matrix n n ℂ => x)).matrix_det
theorem originalU05WickContinuity851 (B : Matrix (Fin 6) (Fin 6) ℂ)
    (hd : B.det ≠ 0) : ContinuousAt originalU05WickDefect851 B := by
  have hI : ContinuousAt (Inv.inv : Matrix (Fin 6) (Fin 6) ℂ → _) B :=
    continuousAt_matrix_inv B (by simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hd)
  have hT : Continuous (Matrix.trace : Matrix (Fin 6) (Fin 6) ℂ → ℂ) := by
    unfold Matrix.trace
    exact continuous_finset_sum _ fun i _ => continuous_id.matrix_elem i i
  have hD : Continuous (Matrix.det : Matrix (Fin 6) (Fin 6) ℂ → ℂ) := originalU05GenericDetContinuous851
  exact (hT.continuousAt.pow 3).sub (hD.continuousAt.mul ((hT.continuousAt.comp hI).pow 3))
theorem originalU05WickLimitViolation851 (B : ℕ → Matrix (Fin 6) (Fin 6) ℂ)
    (L : Matrix (Fin 6) (Fin 6) ℂ) (hd : L.det ≠ 0)
    (hw : originalU05WickDefect851 L ≠ 0)
    (h : Tendsto B atTop (𝓝 L)) :
    ∀ᶠ n in atTop, (B n).det ≠ 0 ∧ originalU05WickDefect851 (B n) ≠ 0 := by
  have ht := (originalU05WickContinuity851 L hd).tendsto.comp h
  have hD : Continuous (Matrix.det : Matrix (Fin 6) (Fin 6) ℂ → ℂ) := originalU05GenericDetContinuous851
  filter_upwards [(hD.continuousAt.tendsto.comp h).eventually (isOpen_ne.mem_nhds hd),
    ht.eventually (isOpen_ne.mem_nhds hw)] with n hn hn'
  exact ⟨hn,hn'⟩
#print axioms originalU05WickDiagonal_formula851
#print axioms originalU05WickTwoDistances851
#print axioms originalU05WickConformalInvariant851
#print axioms originalU05WickContinuity851
#print axioms originalU05WickLimitViolation851
end
end XuGap.NativeSchwartz
