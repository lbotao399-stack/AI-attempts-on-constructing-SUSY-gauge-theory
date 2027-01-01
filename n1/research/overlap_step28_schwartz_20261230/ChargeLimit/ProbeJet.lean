import ChargeLimit.JetFlat

/-! Three derivatives at one base point. The derivative scale adds under products. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace.Probe

open scoped ContDiff
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f g : E → ℝ} {x : E} {A B K L : ℝ}


structure Jet (f : E → ℝ) (x : E) (A K : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  a : 0 ≤ A
  k : 0 ≤ K
  norm : ∀ n : ℕ, n ≤ 3 → ‖iteratedFDeriv ℝ n f x‖ ≤ A * K ^ n

lemma Jet.mono (h : Jet f x A K) (hA : A ≤ B) (hK : K ≤ L) : Jet f x B L :=
  ⟨h.smooth, h.a.trans hA, h.k.trans hK, fun n hn => (h.norm n hn).trans
    (mul_le_mul hA (pow_le_pow_left₀ h.k hK _) (pow_nonneg h.k _) (h.a.trans hA))⟩

lemma Jet.mul (h : Jet f x A K) (i : Jet g x B L) :
    Jet (fun z => f z * g z) x (A * B) (K + L) := by
  refine ⟨h.smooth.mul i.smooth, mul_nonneg h.a i.a, add_nonneg h.k i.k, ?_⟩
  intro n hn
  refine (norm_iteratedFDeriv_mul_le (contDiff_infty.mp h.smooth n) (contDiff_infty.mp i.smooth n) x (n:=n) le_rfl).trans ?_
  rw [add_pow, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (h.norm j (hj'.trans hn))
    (Nat.cast_nonneg (α:=ℝ) (n.choose j))) (i.norm (n-j) (by omega)) (norm_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg h.a (pow_nonneg h.k _)))).trans_eq (by ring)

lemma Jet.prod {ι : Type} (s : Finset ι) {u : ι → E → ℝ} {w : ι → ℝ}
    (h : ∀ i ∈ s, Jet (u i) x (w i) K) :
    Jet (fun z => ∏ i ∈ s, u i z) x (∏ i ∈ s, w i) (s.card * K) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    refine ⟨contDiff_const, zero_le_one, le_rfl, fun n _ => ?_⟩
    by_cases hn : n = 0
    · subst n; simp [norm_iteratedFDeriv_zero]
    rw [iteratedFDeriv_const_of_ne hn]
    simp [zero_pow hn]
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul, add_comm (_ * K) K]
    exact (h i (Finset.mem_insert_self i s)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma Jet.exp (hf : ContDiff ℝ ∞ f) (hK : 0 ≤ K)
    (h : ∀ n : ℕ, 1 ≤ n → n ≤ 3 → ‖iteratedFDeriv ℝ n f x‖ ≤ K ^ n) :
    Jet (Real.exp ∘ f) x (6 * Real.exp (f x)) K := by
  refine ⟨Real.contDiff_exp.comp hf, by positivity, hK, fun n hn => ?_⟩
  have he : ∀ i : ℕ, iteratedDeriv i Real.exp = Real.exp := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [iteratedDeriv_succ, ih, Real.deriv_exp]
  have hb : (n.factorial : ℝ) ≤ 6 := by
    interval_cases n <;> norm_num [Nat.factorial]
  refine (norm_iteratedFDeriv_comp_le Real.contDiff_exp (contDiff_infty.mp hf n) (n:=n) le_rfl x
    (C:=Real.exp (f x)) (D:=K) (fun i _ => ?_) (fun i hi hi' => h i hi (hi'.trans hn))).trans ?_
  · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, he, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le) (pow_nonneg hK _)

end ChargeLimit.Laplace.Probe
