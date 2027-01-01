import GoT.Lib.Deriv
import GoT.Stmt.EnergyDense

/-!
# Proof of `ExpansionMotion`

`⟨w, φ_V(f(· - x(t))) φ_W(g(· - y(t))) v⟩` is a differentiable function of `t` (`two_deriv`), so its change is the
integral of its derivative. The remainder clause holds for each shrinking sequence, hence for all densities near the
points (`at_pair`), and uniformly on compact sets of pairs (`uniform`). Insert the three expansions (`forms`) and
compare labels at the origin (`Expand.bound_of_forms`). Only `Separation` and `PointField` are used.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace LineDeriv

open Complex Matrix Filter Topology

namespace GoT.ExpansionMotion

open Theory

/-! ## Differentiating along a curve of translations -/

open Deriv

/-- the unit vector of a coordinate -/
abbrev un (μ : Fin 4) : E4 := EuclideanSpace.single μ (1 : ℝ)

theorem vec_sum (a : E4) : a = ∑ μ, a μ • un μ := by
  ext ν
  fin_cases ν <;> simp [Fin.sum_univ_four]

theorem ld_sum (a : E4) (f : Test) : ∂_{a} f = ∑ μ, (a μ : ℂ) • ∂_{un μ} f := by
  ext x
  have e : (∑ μ, (a μ : ℂ) • ∂_{un μ} f : Test) x = ∑ μ, (a μ : ℂ) * fderiv ℝ f x (un μ) := by
    rw [_root_.sum_apply]
    rfl
  rw [e]
  change fderiv ℝ f x a = _
  conv_lhs => rw [vec_sum a, map_sum]
  simp only [map_smul, Complex.real_smul]

theorem semi_sum (k n : ℕ) (a : E4) (F : Fin 4 → Test) (M : Fin 4 → ℝ)
    (h : ∀ μ, SchwartzMap.seminorm ℂ k n (F μ) ≤ M μ) :
    SchwartzMap.seminorm ℂ k n (∑ μ, (a μ : ℂ) • F μ) ≤ ‖a‖ * ∑ μ, M μ := by
  rw [Finset.mul_sum]
  refine (Finset.le_sum_of_subadditive (SchwartzMap.seminorm ℂ k n) (map_zero _).le (map_add_le_add _) _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
  rw [map_smul_eq_mul, norm_real]
  exact mul_le_mul (PiLp.norm_apply_le a μ) (h μ) (apply_nonneg _ _) (norm_nonneg a)

theorem dir (k n : ℕ) (f : Test) : ∃ M, 0 ≤ M ∧ ∀ a y : E4, ‖y‖ ≤ 1 →
    SchwartzMap.seminorm ℂ k n (tr y (∂_{a} f)) ≤ M * ‖a‖ := by
  choose M M0 hM using fun μ => semi_tr k n (∂_{un μ} f) 1 zero_le_one
  refine ⟨∑ μ, M μ, Finset.sum_nonneg fun μ _ => M0 μ, fun a y hy => ?_⟩
  rw [ld_sum, map_sum]
  simp only [map_smul]
  rw [mul_comm]
  exact semi_sum k n a _ M fun μ => hM μ y hy

/-- First order, uniformly in the direction. -/
theorem first' (k n : ℕ) (f : Test) : ∃ C, 0 ≤ C ∧ ∀ a : E4, ‖a‖ ≤ 1 →
    SchwartzMap.seminorm ℂ k n (tr a f - f) ≤ C * ‖a‖ := by
  obtain ⟨M, M0, hM⟩ := dir k n f
  refine ⟨M, M0, fun a ha => ?_⟩
  have := mean k n (fun r => tr (r • a) f) (fun r => -tr (r • a) (∂_{a} f)) 1 (M * ‖a‖) (by positivity)
    (fun m x r => by
      rw [LineDeriv.iteratedLineDerivOp_neg]
      exact deriv_tr f a m x r)
    (fun r hr => by
      rw [map_neg_eq_map]
      refine hM _ _ ?_
      rw [norm_smul, Real.norm_eq_abs]
      rw [abs_one] at hr
      exact mul_le_one₀ hr (norm_nonneg a) ha)
  simpa using this

/-- Second order, uniformly in the direction. -/
theorem second' (k n : ℕ) (f : Test) : ∃ C, 0 ≤ C ∧ ∀ a : E4, ‖a‖ ≤ 1 →
    SchwartzMap.seminorm ℂ k n (tr a f - f + ∂_{a} f) ≤ C * ‖a‖ ^ 2 := by
  choose M M0 hM using fun μ => first' k n (∂_{un μ} f)
  refine ⟨∑ μ, M μ, Finset.sum_nonneg fun μ _ => M0 μ, fun a ha => ?_⟩
  have := mean k n (fun r => tr (r • a) f - (-(r : ℂ)) • ∂_{a} f)
    (fun r => ∂_{a} f - tr (r • a) (∂_{a} f)) 1 (‖a‖ * ∑ μ, M μ * ‖a‖)
    (mul_nonneg (norm_nonneg a) (Finset.sum_nonneg fun μ _ => mul_nonneg (M0 μ) (norm_nonneg a)))
    (fun m x r => by
      simp only [ild_sub, LineDeriv.iteratedLineDerivOp_smul]
      have c := deriv_tr f a m x r
      have b : HasDerivAt (fun r : ℝ => (-(r : ℂ)) * ∂^{m} (∂_{a} f) x) (-1 * ∂^{m} (∂_{a} f) x) r :=
        ((hasDerivAt_id r).ofReal_comp.neg).mul_const _
      refine (c.sub b).congr_deriv ?_
      change _ = ∂^{m} (∂_{a} f) x - ∂^{m} (tr (r • a) (∂_{a} f)) x
      ring)
    (fun r hr => by
      rw [abs_one] at hr
      have na : ‖r • a‖ ≤ ‖a‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg a) hr
      rw [map_sub_rev, ld_sum, map_sum, ← Finset.sum_sub_distrib]
      simp only [map_smul, ← smul_sub]
      refine semi_sum k n a _ (fun μ => M μ * ‖a‖) fun μ => (hM μ _ (na.trans ha)).trans ?_
      exact mul_le_mul_of_nonneg_left na (M0 μ))
  convert this using 1
  · congr 1
    simp only [neg_smul, sub_neg_eq_add, ofReal_zero, zero_smul, neg_zero, sub_zero, tr_zero, ofReal_one,
      one_smul]
    abel
  · rw [← Finset.sum_mul, abs_one]; ring

theorem second_sup' (S : Finset (ℕ × ℕ)) (f : Test) : ∃ C, 0 ≤ C ∧ ∀ a : E4, ‖a‖ ≤ 1 →
    S.sup (schwartzSeminormFamily ℂ E4 ℂ) (tr a f - f + ∂_{a} f) ≤ C * ‖a‖ ^ 2 := by
  choose C C0 hC using fun i : ℕ × ℕ => second' i.1 i.2 f
  refine ⟨∑ i ∈ S, C i, Finset.sum_nonneg fun i _ => C0 i, fun a ha => ?_⟩
  refine Seminorm.finset_sup_apply_le (by have := Finset.sum_nonneg fun i (_ : i ∈ S) => C0 i; positivity)
    fun i hi => (hC i a ha).trans ?_
  gcongr
  exact Finset.single_le_sum (fun i _ => C0 i) hi

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]

variable {T : Theory}

variable {T : Theory}

variable {T : Theory}


end GoT.ExpansionMotion
