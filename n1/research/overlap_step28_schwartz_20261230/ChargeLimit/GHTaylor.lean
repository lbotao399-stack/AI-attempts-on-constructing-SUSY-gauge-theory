import ChargeLimit.GHSymbol

/-! A fourth order expansion with a uniform fifth order remainder for the centered real difference. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.Holonomy

open Matrix
open Annulus (axis index boxes)
open Infrared (z)
open Screening (mesh mesh_pos)
open FiniteDet (momentum slot)
variable {N : ℕ+} {i j a b m n : Fin 4} {c : Root} {r h t s l μ : ℝ} {u v w : Space}
variable {C a₀ : ℝ} {f : ℝ → ℝ}

def polynomial (f : ℝ → ℝ) (a : ℝ) :=
  f 0 + a * deriv f 0 + a^2/2 * deriv (deriv f) 0 + a^3/6 * iteratedDeriv 3 f 0 +
    a^4/24 * iteratedDeriv 4 f 0

lemma polynomial_eq (ha : 0 < a₀) (hf : ContDiff ℝ 5 f) :
    taylorWithinEval f 4 (Icc 0 a₀) 0 a₀ = polynomial f a₀ := by
  have e (n : ℕ) (hn : n ≤ 5) :
      iteratedDerivWithin n f (Icc 0 a₀) 0 = iteratedDeriv n f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ha)
      (hf.of_le (by exact_mod_cast hn)).contDiffAt (left_mem_Icc.mpr ha.le)
  rw [taylorWithinEval_succ,taylorWithinEval_succ,taylorWithinEval_succ,taylorWithinEval_succ,
    taylor_within_zero_eval,e 4 (by decide),e 3 (by decide),e 2 (by decide),e 1 (by decide)]
  norm_num [polynomial,show iteratedDeriv 2 f = deriv (deriv f) by
    rw [show 2 = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]]
  ring

lemma one_side (ha : 0 < a₀) (hf : ContDiff ℝ 5 f)
    (hk : ∀ y ∈ Icc 0 a₀, ‖iteratedDeriv 5 f y‖ ≤ C) :
    |f a₀ - polynomial f a₀| ≤ C * a₀^5 / 24 := by
  have ht := taylor_mean_remainder_bound (n:=4) (C:=C) ha.le
    (f:=f) hf.contDiffOn (right_mem_Icc.mpr ha.le)
  rw [polynomial_eq ha hf] at ht
  have hu (y : ℝ) (hy : y ∈ Icc 0 a₀) :
      ‖iteratedDerivWithin 5 f (Icc 0 a₀) y‖ ≤ C := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ha) hf.contDiffAt hy]
    exact hk _ hy
  simpa [Nat.factorial,Real.norm_eq_abs] using ht hu

lemma polynomial_even (f : ℝ → ℝ) (a : ℝ) :
    (polynomial f a + polynomial (fun x => f (-x)) a) / 2 - f 0 =
      Screening.quad f * a^2 + iteratedDeriv 4 f 0 * a^4/24 := by
  have he : deriv (fun x => f (-x)) = -(fun x => deriv f (-x)) :=
    funext (fun x => deriv_comp_neg f x)
  simp only [polynomial,he,deriv.neg,deriv_comp_neg,iteratedDeriv_comp_neg,neg_zero,
    Screening.quad,smul_eq_mul]
  ring

end ChargeLimit.VectorLoop.Holonomy
