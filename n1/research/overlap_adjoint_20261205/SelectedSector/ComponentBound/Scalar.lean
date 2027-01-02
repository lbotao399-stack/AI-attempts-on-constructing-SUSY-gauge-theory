import ComponentBound.Moment

/-! Evaluate the complete marginal price. Distinct old blocks retain their decay and selected labels retain their own ratio weights. -/
namespace XuGap.ComponentBound
noncomputable section
open scoped BigOperators

open Filter Topology MeasureTheory
open scoped ENNReal
open Guarded (factor fourth)
variable {K R D B μ : ℝ} {d n : ℕ}
open PhysicalWindows (Coordinate)
open Step17Source.Occupied.Marked
open MovingIntegral (Limit)
variable {l m : ℕ} {I Γ J : Type} [Fintype I] [Fintype Γ]
    (lab : Γ ↪ RatioLabel (Coordinate (l*m)) I) (order : J × Fin 3 ≃ I) (sel : Finset J)
    (x : RatioLabel (Coordinate (l*m)) I → ℝ)
    {β : ℂ} {f : ℕ} {η : ℝ}
    (hn : ∀ i, 0 ≤ x (lab i)) (hu : ∀ i, x (lab i) ≤ 1)
    (hk : 0 < K) (hr : 12*K ≤ R^2) (hd : 0 ≤ D) (hb : 0 ≤ B)
    (hc : phase β (Fintype.card I) ≤ Real.exp (η*f))

def scalar (K R η D B : ℝ) (n f : ℕ) :=
  Real.exp (η*f) * (D^n*B * (∏ i, Real.exp (2+8*K)*x (lab i)) *
    Real.exp (-R^2/(32*K)*sel.card) * moment K n (Fintype.card I))

include hn hu hk hr hd hb hc in
theorem unmarked (n : ℕ) :
    Limit lab order sel β K R x n D B ≤
      ENNReal.ofReal (scalar lab sel x K R η D B n f) := by
  have hp : 0 ≤ ∏ i, Real.exp (2+8*K)*x (lab i) :=
    Finset.prod_nonneg fun i _ => mul_nonneg (Real.exp_nonneg _) (hn i)
  unfold Limit GroupedPaths.integralPrice scalar
  rw [Fintype.card_coe,Fintype.card_fin,Nat.cast_ofNat,root hk]
  conv_rhs => rw [ENNReal.ofReal_mul (Real.exp_nonneg _),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hc)
    (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl
      (GeneratedSeries.fourth (x ∘ lab) hn hu hk)) (old hk hr _)) le_rfl)

end
end XuGap.ComponentBound
#print axioms XuGap.ComponentBound.scalar
#print axioms XuGap.ComponentBound.unmarked
