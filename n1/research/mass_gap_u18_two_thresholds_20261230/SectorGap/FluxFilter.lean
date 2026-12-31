import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A positive-time test that removes two Taylor orders

The matrix need not be symmetric or positive at any fixed cutoff. The
test evaluates a bivariate quadratic at the omitted corner (0,0).
-/

noncomputable section
namespace SectorGap.FluxTest

abbrev Table := Fin 3 → Fin 3 → ℝ
def step : Fin 3 → ℝ := ![1,2,3]
def w : Fin 3 → ℝ := ![3,-3,1]
def read (M : Table) : ℝ := ∑ j, ∑ k, w j * w k * M j k

def quad (f u v p q r : ℝ) : Table := fun j k =>
  f + u * step j + v * step k + p * step j ^ 2 + q * step j * step k + r * step k ^ 2

/-- The five coefficients need no bounds and can change with the cutoff. -/
def Balance (M : Table) (f b : ℝ) : Prop :=
  ∃ u v p q r : ℝ, ∀ j k, |M j k - quad f u v p q r j k| ≤ b

theorem reproduce (f u v p q r : ℝ) : read (quad f u v p q r) = f := by
  simp [read, quad, w, step, Fin.sum_univ_succ]
  ring

theorem price {M P : Table} {b : ℝ} (h : ∀ j k, |M j k - P j k| ≤ b) :
    |read M - read P| ≤ 49 * b := by
  unfold read
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j, ∑ k, |w j * w k| * b := by
      refine Finset.sum_le_sum fun j _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h j k) (abs_nonneg _)
    _ = _ := by
      norm_num [w, Fin.sum_univ_succ]
      ring

theorem Balance.recover {M : Table} {f b : ℝ} (h : Balance M f b) :
    |read M - f| ≤ 49 * b := by
  obtain ⟨u,v,p,q,r,t⟩ := h
  simpa only [reproduce] using price t

/-- Sharp even for a positive semidefinite error matrix. -/
def extremal (b : ℝ) : Table := fun j k =>
  b * (![1,-1,1] : Fin 3 → ℝ) j * (![1,-1,1] : Fin 3 → ℝ) k

theorem sharp {b : ℝ} (hb : 0 ≤ b) :
    Balance (extremal b) 0 b ∧ read (extremal b) = 49 * b := by
  constructor
  · refine ⟨0,0,0,0,0,fun j k => ?_⟩
    fin_cases j <;> fin_cases k <;> simp [extremal,quad,abs_of_nonneg hb]
  · simp [read,w,extremal,Fin.sum_univ_succ]
    ring

theorem extremal_pos {b : ℝ} (hb : 0 ≤ b) (v : Fin 3 → ℝ) :
    0 ≤ ∑ j, ∑ k, v j * v k * extremal b j k := by
  have h := mul_nonneg hb (sq_nonneg (v 0 - v 1 + v 2))
  exact h.trans_eq (by simp [extremal, Fin.sum_univ_succ]; ring)

/-- All one- and two-node principal minors can be nonnegative even
when the signed test is strictly negative, with zero balance error. -/
theorem pairs_miss :
    ∃ M : Table, Balance M (-1) 0 ∧ read M = -1 ∧
      ∀ j k, M j k = M k j ∧ 0 < M j j ∧ (M j k) ^ 2 ≤ M j j * M k k := by
  refine ⟨quad (-1) 0 0 (-1) 10 (-1), ⟨0,0,-1,10,-1,fun j k => by simp⟩,
    reproduce _ _ _ _ _ _, fun j k => ?_⟩
  fin_cases j <;> fin_cases k <;> norm_num [quad,step]

/-- The row price 7 cannot be improved by more nodes on [1,3].
The polynomial 2 (x - 2)² - 1 is bounded in absolute value by one. -/
theorem minimax {n : ℕ} (a x : Fin n → ℝ)
    (box : ∀ j, x j ∈ Set.Icc (1 : ℝ) 3)
    (mass : ∑ j, a j = 1) (first : ∑ j, a j * x j = 0)
    (second : ∑ j, a j * x j ^ 2 = 0) : 7 ≤ ∑ j, |a j| := by
  have e : ∑ j, a j * (2 * (x j - 2) ^ 2 - 1) = 7 := by
    calc
      _ = 2 * (∑ j, a j * x j ^ 2) - 8 * (∑ j, a j * x j) + 7 * ∑ j, a j := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [second,first,mass]; norm_num
  rw [← e]
  refine Finset.sum_le_sum fun j _ => (le_abs_self _).trans ?_
  have z : |2 * (x j - 2) ^ 2 - 1| ≤ 1 := by
    obtain ⟨l,u⟩ := box j
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (x j - 2)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr u)]
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left z (abs_nonneg _)).trans_eq (mul_one _)

/-- Calibration is separate from the balance of the reflected words.
Only the real part of one signed quadratic form is used. -/
theorem lower {M : Table} {a e f b d : ℝ} (ha : 0 < a)
    (cal : |f - a * e| ≤ a * b) (h : Balance M f (a * b))
    (pos : - (a * d) ≤ read M) : -e ≤ 50 * b + d := by
  apply (mul_le_mul_iff_of_pos_left ha).mp
  linarith only [(abs_le.mp cal).2,(abs_le.mp h.recover).2,pos]

end SectorGap.FluxTest

#print axioms SectorGap.FluxTest.reproduce
#print axioms SectorGap.FluxTest.price
#print axioms SectorGap.FluxTest.Balance.recover
#print axioms SectorGap.FluxTest.sharp
#print axioms SectorGap.FluxTest.extremal_pos
#print axioms SectorGap.FluxTest.pairs_miss
#print axioms SectorGap.FluxTest.minimax
#print axioms SectorGap.FluxTest.lower
