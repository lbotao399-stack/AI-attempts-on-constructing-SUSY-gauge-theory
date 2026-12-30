import PwrClaim

/-!
# Rational-time powers on the real spectrum of a self-adjoint half step
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open scoped NNReal ComplexOrder
open OsReflection
namespace HeatPower
variable {T : Theory}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P : ℝ≥0 → H →L[ℂ] H}

theorem time_nat (b : Heat P) (m : ℕ) (x : ℝ≥0) : P ((m : ℝ≥0) * x) = P x ^ m := by
  induction m with
  | zero => simp [b.zero]
  | succ m h => rw [Nat.cast_succ,add_mul,one_mul,b.add,h,pow_succ]

theorem time_sa (b : Heat P) (x : ℝ≥0) : IsSelfAdjoint (P x) := b.adjoint x

theorem power_cont (s : ℝ≥0) : Continuous (heatPoint s) := by
  exact Complex.continuous_ofReal.comp (continuous_norm.rpow_const fun z => Or.inr s.coe_nonneg)

theorem half_power (z : ℂ) (h : z = ↑z.re) (m n : ℕ) (hn : 0 < n) :
    heatPoint ((m : ℝ≥0) / n) (z ^ (2*n)) = z ^ (2*m) := by
  rw [heatPoint,norm_pow,NNReal.coe_div,NNReal.coe_natCast,NNReal.coe_natCast,
    ← Real.rpow_natCast_mul (norm_nonneg _)]
  have d : ((↑(2*n : ℕ) : ℝ) * (m / (n : ℝ))) = ↑(2*m : ℕ) := by
    push_cast
    have p : (n : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [d,Real.rpow_natCast,pow_mul,pow_mul,Complex.ofReal_pow]
  congr 1
  rw [h,Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.ofReal_pow]

#print axioms HeatPower.time_nat
#print axioms HeatPower.time_sa
#print axioms HeatPower.power_cont
#print axioms HeatPower.half_power
end HeatPower
