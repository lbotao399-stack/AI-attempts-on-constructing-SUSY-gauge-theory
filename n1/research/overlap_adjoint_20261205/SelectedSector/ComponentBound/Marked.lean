import ComponentBound.Scalar

/-! Sum all fresh subsets once, using a second cover reserve. No factor proportional to the number of occurrences is multiplied into the old selection. -/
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

open Guarded (Record guards)
variable [DecidableEq J] {Query : Type} (rows : Fin d → Record Query J)

include hn hu hk hr hd hb hc in
theorem marked (n : ℕ) (hm : μ ≤ R^2/(64*K))
    (extra : Real.exp (-R^2/(64*K))*((guards rows \ sel).card:ℝ) ≤ η*f) :
    RareIntegral.price lab order rows sel β K R μ x n D B ≤
      ENNReal.ofReal (scalar lab sel x K R (2*η) D B n f) := by
  have a := (mul_le_mul_of_nonneg_right (fresh hk hr hm)
    (Nat.cast_nonneg (α:=ℝ) (guards rows \ sel).card)).trans extra
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr a))
    (unmarked lab order sel x hn hu hk hr hd hb hc n)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  unfold scalar
  rw [← mul_assoc,← Real.exp_add,show η*f+η*f = 2*η*f by ring]

end
end XuGap.ComponentBound
#print axioms XuGap.ComponentBound.marked
