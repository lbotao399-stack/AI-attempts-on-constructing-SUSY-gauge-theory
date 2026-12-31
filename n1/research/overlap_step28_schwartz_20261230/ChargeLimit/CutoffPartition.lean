import ChargeLimit.EmptyWord
import ChargeLimit.CutoffOdd
import Paper.Step03

/-! The partition function, including its fixed orientation, and
the empty reading at every finite cutoff. -/
noncomputable section
open Paper Filter
open scoped ComplexOrder
namespace ChargeLimit.Finite
open Ordered
variable {N : ℕ+} {L : Regulators}

theorem denominator_ne (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c) :
    latticeIntegral (N:=N) β c (fun _ => 1) ≠ 0 := by
  have h := ((Paper.step03 (N:=N)).2.2.1 β c hc).2.1.ne'
  exact fun he => h (by rw [he,zero_div])

theorem always_normalized (h : L.Scaling) (n : ℕ) : L.denominator n ≠ 0 :=
  denominator_ne _ h.cutoff

theorem normalized_blank (h : L.Scaling) (n : ℕ) : L.correlation emptyLabels blank n = 1 :=
  (L.order_zero n).trans (div_self (always_normalized h n))

theorem normalized_empty (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c)
    (a : ℝ) (Z : Matrix Paper.Field Paper.Field ℂ) (l : Fin 0 → Paper.Field) (f : Points 0 → ℂ) :
    latticeCorrelation (N:=N) a β c Z l f = f 0 := by
  simp only [latticeCorrelation,List.ofFn_zero,List.prod_nil,mul_zero,pow_zero,one_mul,
    expectation,div_self (denominator_ne β hc),mul_one]
  rw [Fintype.sum_unique]
  exact congrArg f (Subsingleton.elim _ _)

end ChargeLimit.Finite
