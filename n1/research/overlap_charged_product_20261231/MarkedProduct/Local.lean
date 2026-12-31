import MarkedProduct.Expansion
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.NormNum

/-! Uniform passage from the individual errors in (4) to the finite bound. The scale index starts at zero. -/

noncomputable section

open Filter Topology Set Function

namespace MarkedProduct

def tailBudget (C d : ℝ) : ℝ :=
  C * d ^ (-(5:ℝ)/4) * ∑' j : ℕ, (j:ℝ) ^ (-(5:ℝ)/4)

theorem tail_sum {C d : ℝ} {q : ℕ} {x r : ℕ → ℝ}
    (c : 0 ≤ C) (t : 0 < d) (b : ∀ j ≤ q, d * len j ≤ x j)
    (h : ∀ j < q, |r j| ≤ C * x (j+1) ^ (-(5:ℝ)/4)) :
    ∑ j ∈ Finset.range q, |r j| ≤ tailBudget C d := by
  let s := -(5:ℝ)/4
  have z : Summable (fun j : ℕ => (j : ℝ)^s) :=
    Real.summable_nat_rpow.mpr (by norm_num [s])
  have p : ∀ j : ℕ, 0 ≤ (j:ℝ)^s := fun _ => by positivity
  have l : (∑ j ∈ Finset.range q, len (j+1)^s) ≤ ∑' j : ℕ, (j:ℝ)^s := by
    have y : (∑ j ∈ Finset.range q, len (j+1)^s) =
        ∑ j ∈ (Finset.range q).image (fun j : ℕ => (j + 2 : ℕ)), (↑j : ℝ)^s := by
      rw [Finset.sum_image (fun _ _ _ _ h' => Nat.add_right_cancel h')]
      exact Finset.sum_congr rfl fun j _ => by simp [len, add_assoc, one_add_one_eq_two]
    rw [y]
    exact z.sum_le_tsum _ (fun i _ => p i)
  apply le_trans _ (mul_le_mul_of_nonneg_left l (show 0 ≤ C * d^s by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => (h j (Finset.mem_range.mp hj)).trans ?_
  rw [mul_assoc, ← Real.mul_rpow t.le (len_pos _).le]
  apply mul_le_mul_of_nonneg_left _ c
  exact Real.rpow_le_rpow_of_nonpos (mul_pos t (len_pos _)) (b (j+1) (Finset.mem_range.mp hj))
    (by norm_num)

structure LocalData (β lam x : ℕ → ℝ) (L κ C d : ℝ) (q : ℕ) : Prop where
  slope : 0 < d
  scale : ∀ j ≤ q, d * len j ≤ x j
  bound : 0 ≤ C
  expansion : ∃ (J : ℕ → ℝ → ℝ) (u P : ℕ → ℝ),
    Difference J u L q ∧
    (∀ j ≤ q, ∀ᶠ δ in 𝓝[>] (0:ℝ), |J j δ - κ * Real.log (1/δ)| ≤ C) ∧
    (∀ j ≤ q, |P j| ≤ C / x j) ∧
    ∀ j < q, |remainder β lam u P j| ≤ C * x (j+1) ^ (-(5:ℝ)/4)

theorem loop_of_local {β lam x : ℕ → ℝ} {L κ C d : ℝ} {q : ℕ}
    (u : LocalData β lam x L κ C d q) :
    Loop β lam L κ (C + C/d) (tailBudget C d) q := by
  obtain ⟨J,v,P,t,p,w,h⟩ := u.expansion
  have c := u.bound
  have b := u.slope
  have k : ∀ j ≤ q, |P j| ≤ C / d := by
    intro j hj
    exact (w j hj).trans (div_le_div_of_nonneg_left c b
      ((le_mul_of_one_le_right b.le (len_min j)).trans (u.scale j hj)))
  refine ⟨J,v,P,t,fun j hj => (p j hj).mono fun δ r =>
    r.trans (le_add_of_nonneg_right (div_nonneg c b.le)), ?_,
    tail_sum c b u.scale h⟩
  apply (abs_sub _ _).trans
  linarith only [k q le_rfl,k 0 (Nat.zero_le _),c]

end MarkedProduct

#print axioms MarkedProduct.tail_sum
#print axioms MarkedProduct.loop_of_local
