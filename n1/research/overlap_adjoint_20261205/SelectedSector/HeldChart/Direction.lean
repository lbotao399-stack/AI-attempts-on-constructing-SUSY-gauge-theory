import HeldChart.Prices

/-! Vary the copied links by actual left multiplication. One direction in the normed input space acts at every site. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix NormedSpace Filter Topology
open scoped Matrix Matrix.Norms.Operator ContDiff
open MeasureTheory Set


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {x : E} {t D C : ℝ}

theorem linear (L : E →L[ℝ] (Fin 3 → ℝ)) (ht : 0 ≤ t) (hd : 0 ≤ D)
    (le : ‖L‖ ≤ D) : speed K x t D (fun w => t • L w) := by
  let B := t • L
  change speed K x t D B
  refine ⟨B.contDiff,fun k hk _ => ?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  cases i with
  | zero =>
    rw [norm_iteratedFDeriv_one,B.fderiv,pow_one]
    unfold B
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left le ht
  | succ i =>
    rw [← norm_iteratedFDeriv_fderiv]
    have e : fderiv ℝ B = fun _ => B := funext fun _ => B.fderiv
    rw [e,iteratedFDeriv_const_of_ne (by omega : i+1 ≠ 0),Pi.zero_apply,norm_zero]
    positivity

def leftRead (p : Mat2 × (Fin 3 → ℝ)) := exp (lie p.2) * p.1

theorem left_smooth : ContDiff ℝ ∞ leftRead :=
  (smooth_exp.comp (lie.contDiff.comp contDiff_snd)).mul contDiff_fst

def left {J : Type} (L : J → E →L[ℝ] (Fin 3 → ℝ)) (U : J → SU2) (t : ℝ) (w : E) (i : J) :=
  link (t • L i w) * U i

theorem left_center {J : Type} (L : J → E →L[ℝ] (Fin 3 → ℝ)) (U : J → SU2) :
    left L U t 0 = U := by
  ext i : 1
  simp [left,link_zero]

theorem left_cont {J : Type} (L : J → E →L[ℝ] (Fin 3 → ℝ)) (U : J → SU2) (i : J) :
    Continuous (fun w => left L U t w i) :=
  by
    have c : Continuous (fun w => t • L i w) := by fun_prop
    exact (continuous_link.comp c).mul (continuous_const (y := U i))

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.linear
#print axioms XuGap.HeldChart.leftRead
#print axioms XuGap.HeldChart.left_smooth
#print axioms XuGap.HeldChart.left
#print axioms XuGap.HeldChart.left_center
#print axioms XuGap.HeldChart.left_cont
