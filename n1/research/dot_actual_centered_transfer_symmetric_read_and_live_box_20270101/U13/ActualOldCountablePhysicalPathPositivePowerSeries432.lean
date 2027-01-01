import ActualOldCountablePhysicalPathPositiveRowColumn432

/-! Literal native power and disjoint degree series positive
row/column recurrence. Source-only. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators ENNReal Matrix
noncomputable section
namespace ActualCountableColorPath
variable {I J Read:Type}

theorem positiveRowMass_one [Fintype I][DecidableEq I](i:I)(c:Fin 3):
    (one:ActualCountableColorPath I I Read).positiveRowMass i c=1:=by
  classical
  unfold positiveRowMass positiveEntryMass pricedEntry one
  simp only [tsum_fintype,Finset.univ_unique,Finset.sum_singleton,mul_one]
  simp [Matrix.one_apply]
theorem positiveColumnMass_one [Fintype I][DecidableEq I](j:I)(d:Fin 3):
    (one:ActualCountableColorPath I I Read).positiveColumnMass j d=1:=by
  classical
  unfold positiveColumnMass positiveEntryMass pricedEntry one
  simp only [tsum_fintype,Finset.univ_unique,Finset.sum_singleton,mul_one]
  simp [Matrix.one_apply,eq_comm]

theorem positiveRowMass_pow_le [Fintype I][DecidableEq I](E:ActualCountableColorPath I I Read)
    (b:ℝ≥0∞)(hE:∀i c,E.positiveRowMass i c≤b):
    ∀n:ℕ,∀i c,(E.pow n).positiveRowMass i c≤b^n:=by
  intro n
  induction n with
  | zero=>intro i c; simp [pow,positiveRowMass_one]
  | succ n ih=>
    intro i c
    simp only [pow]
    exact (positiveRowMass_mul_le E (E.pow n) i c (b^n) ih).trans
      (by rw [pow_succ']; exact mul_le_mul_right' (hE i c) _)

theorem positiveColumnMass_pow_le [Fintype I][DecidableEq I](E:ActualCountableColorPath I I Read)
    (b:ℝ≥0∞)(hE:∀i c,E.positiveColumnMass i c≤b):
    ∀n:ℕ,∀j d,(E.pow n).positiveColumnMass j d≤b^n:=by
  intro n
  induction n with
  | zero=>intro j d; simp [pow,positiveColumnMass_one]
  | succ n ih=>
    intro j d
    simp only [pow]
    exact (positiveColumnMass_mul_le E (E.pow n) j d b hE).trans
      (by rw [pow_succ']; exact mul_le_mul_left' (ih j d) _)

theorem positiveEntryMass_series_le (A:ℕ→ActualCountableColorPath I J Read)
    (a:ℕ→ℂ)(ha:∀n,‖a n‖≤1)(i:I)(j:J)(c d:Fin 3):
    (series a A).positiveEntryMass i j c d≤∑'n,(A n).positiveEntryMass i j c d:=by
  unfold positiveEntryMass
  rw [show (series a A).Path i j=(Σn:ℕ,(A n).Path i j) from rfl,ENNReal.tsum_sigma]
  apply ENNReal.tsum_le_tsum
  intro n
  apply ENNReal.tsum_le_tsum
  intro p
  unfold pricedEntry
  simp only [series,Matrix.smul_apply,smul_eq_mul,norm_mul]
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (norm_nonneg _) (ha n)) ((A n).weight_nonneg _ _ _)

theorem positiveRowMass_series_le (A:ℕ→ActualCountableColorPath I J Read)
    (a:ℕ→ℂ)(ha:∀n,‖a n‖≤1)(i:I)(c:Fin 3):
    (series a A).positiveRowMass i c≤∑'n,(A n).positiveRowMass i c:=by
  unfold positiveRowMass
  calc
    _≤∑'j:J,∑'d:Fin 3,∑'n,(A n).positiveEntryMass i j c d:=
      ENNReal.tsum_le_tsum(fun j=>ENNReal.tsum_le_tsum(fun d=>positiveEntryMass_series_le A a ha i j c d))
    _=∑'j:J,∑'n,∑'d:Fin 3,(A n).positiveEntryMass i j c d:=by
      apply tsum_congr; intro j; rw [ENNReal.tsum_comm]
    _=_:=by rw [ENNReal.tsum_comm]

theorem positiveColumnMass_series_le (A:ℕ→ActualCountableColorPath I J Read)
    (a:ℕ→ℂ)(ha:∀n,‖a n‖≤1)(j:J)(d:Fin 3):
    (series a A).positiveColumnMass j d≤∑'n,(A n).positiveColumnMass j d:=by
  unfold positiveColumnMass
  calc
    _≤∑'i:I,∑'c:Fin 3,∑'n,(A n).positiveEntryMass i j c d:=
      ENNReal.tsum_le_tsum(fun i=>ENNReal.tsum_le_tsum(fun c=>positiveEntryMass_series_le A a ha i j c d))
    _=∑'i:I,∑'n,∑'c:Fin 3,(A n).positiveEntryMass i j c d:=by
      apply tsum_congr; intro i; rw [ENNReal.tsum_comm]
    _=_:=by rw [ENNReal.tsum_comm]

end ActualCountableColorPath
end
end Step17Source.Occupied.Marked
