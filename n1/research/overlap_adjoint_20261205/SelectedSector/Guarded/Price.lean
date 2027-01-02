import Guarded.Events

/-! The extra Gaussian cost per newly required edge follows from the fourth root in the common-law estimate. Already selected edges cost nothing further. -/
namespace XuGap.Guarded
noncomputable section
open scoped BigOperators

open GroupedPaths MeasureTheory Matrix
open scoped ENNReal
variable {J χ ι : Type} [Fintype χ]
    (coord : J × χ ↪ ι) (old U : Finset J)
variable {γ : Type} [Fintype γ] [Fintype ι] [DecidableEq J]
    (β : ℂ) (K D a R S : ℝ) (k : ℕ) (x : γ → ℝ) (B μ : ℝ)

def factor (n : ℕ) (K a R μ : ℝ) :=
  Real.exp (μ + (2*a*K*(n:ℝ) - a*R^2)/4)

theorem fourth (u : ℝ) :
    (ENNReal.ofReal (Real.exp u))^(1/4:ℝ) = ENNReal.ofReal (Real.exp (u/4)) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num),← Real.exp_mul]
  congr 2
  ring

theorem marked_price (sep : Disjoint old U) :
    ENNReal.ofReal (Real.exp (μ*(U.card:ℝ))) *
      integralPrice β K D a R S k (embed coord (old ∪ U)) x B =
      (ENNReal.ofReal (factor (Fintype.card χ) K a R μ))^U.card *
        integralPrice β K D a R S k (embed coord old) x B := by
  let d := 2*a*K*(Fintype.card χ:ℝ)-a*R^2
  have e : Real.exp (d * ((old.card:ℝ) + U.card)/4) =
      Real.exp (d * old.card/4) * Real.exp (d * U.card/4) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have p : factor (Fintype.card χ) K a R μ ^ U.card =
      Real.exp (μ*U.card) * Real.exp (d*U.card/4) := by
    rw [factor,← Real.exp_nat_mul,← Real.exp_add]
    unfold d
    congr 1
    ring
  rw [← ENNReal.ofReal_pow (show 0 ≤ factor (Fintype.card χ) K a R μ from (Real.exp_pos _).le),
    p,ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp only [integralPrice,Fintype.card_coe,Finset.card_union_of_disjoint sep,Nat.cast_add,
    fourth]
  rw [e,ENNReal.ofReal_mul (Real.exp_pos _).le]
  unfold d
  ac_rfl

omit [DecidableEq J] in
theorem scale_price {w : ℝ} (hw : 0 ≤ w) :
    integralPrice β K D a R S k (embed coord old) x (w * B) =
      ENNReal.ofReal w * integralPrice β K D a R S k (embed coord old) x B := by
  unfold integralPrice
  rw [ENNReal.ofReal_mul hw]
  ac_rfl

end
end XuGap.Guarded
#print axioms XuGap.Guarded.factor
#print axioms XuGap.Guarded.fourth
#print axioms XuGap.Guarded.marked_price
#print axioms XuGap.Guarded.scale_price
