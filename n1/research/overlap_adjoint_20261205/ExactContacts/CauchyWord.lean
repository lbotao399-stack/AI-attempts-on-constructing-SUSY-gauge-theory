import ExactContacts.WordControl

/-!
# Cauchy estimates uniform through all kernel crossings
-/

noncomputable section
open scoped Matrix ComplexConjugate Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.WardGram
open Filter Topology

namespace ExactContacts.Majorana

variable {N k : ℕ} [NeZero N]

omit [NeZero N] in
theorem polynomial_slope {F : ℂ → ℂ} (d : Differentiable ℂ F) {r : ℕ} {z : ℂ} {C L : ℝ}
    (h : 0 ≤ L) (w : 0 ≤ C) (g : ∀ y : ℂ, ‖F y‖ ≤ (1 + ‖y-z‖*L)^r * C) :
    ‖deriv F z‖ ≤ Real.exp 1 * C * (r*L) := by
  have t : Tendsto (fun x : ℝ => Real.exp 1 * C * x) (𝓝[>] ((r:ℝ)*L))
      (𝓝 (Real.exp 1 * C * (r*L))) :=
    (continuous_const.mul continuous_id).continuousWithinAt
  apply ge_of_tendsto t
  filter_upwards [self_mem_nhdsWithin] with x a
  change (r:ℝ)*L < x at a
  have p : 0 < x := (by positivity : (0:ℝ) ≤ ↑r * L).trans_lt a
  rw [← div_inv_eq_mul]
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (inv_pos.mpr p)
    d.diffContOnCl fun y b => (g y).trans (mul_le_mul_of_nonneg_right ?_ w)
  rw [Metric.mem_sphere,dist_eq_norm] at b
  rw [b,add_comm]
  refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) r).trans ?_
  rw [←Real.exp_nat_mul,Real.exp_le_exp,←mul_assoc,mul_right_comm,←div_eq_mul_inv]
  exact (div_le_one p).mpr a.le

variable {A B : Kernel N} (s : Skew A) (u : Skew B) (f : Rows N k)

omit [NeZero N] in
theorem line_skew (j : Skew A) (t : Skew B) (z : ℂ) : Skew (A + z • B) := by
  intro i l
  simp only [Matrix.add_apply,Matrix.smul_apply,j i l,t i l,smul_neg,neg_add]

theorem line_entire (A B : Kernel N) (f : Rows N k) :
    Differentiable ℂ fun z : ℂ => orderedWord N k (A + z • B) f :=
  word_entire (fun i j => by simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]; fun_prop) _

include s u in
theorem word_slope (e : Even N) {z : ℂ} (h : ‖A + z • B‖ ≤ 1) :
    ‖deriv (fun t : ℂ => orderedWord N k (A + t • B) f) z‖ ≤
      Real.exp 1 * (∏ i, len (f i)) * (↑((N-k)/2 : ℕ) * ‖B‖) := by
  refine polynomial_slope (line_entire A B f) (norm_nonneg _)
    (Finset.prod_nonneg fun _ _ => len_nonneg _) fun y => ?_
  apply word_growth e (line_skew s u _) f (by positivity)
  calc
    _ = ‖A + z • B + (y-z) • B‖ := by rw [sub_smul]; abel_nf
    _ ≤ 1 + ‖y-z‖*‖B‖ := (norm_add_le _ _).trans (add_le_add h (norm_smul _ _).le)

end ExactContacts.Majorana
