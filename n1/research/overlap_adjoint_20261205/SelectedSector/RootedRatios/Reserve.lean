import RootedRatios.Deletion

/-! Use the unused part of the actual label budget to pay for changes of the complementary partition. No cover cost of the initial set is needed. -/
namespace XuGap.RootedRatios
noncomputable section
open scoped BigOperators

open ActualNativeFaceSelectorBall851 (Site)
open IndependentRatios (Vacuum Inserted Separated)
open RatioGas (attached pointed volume)
open scoped Classical
variable {I : Type} {m : ℕ} [NeZero m] (A : I → Finset (Site m))
    (D S : Finset (Site m)) (z : Site m)
    (b : Finset I → ℂ) {r : ℕ} {R : ℝ}
    (h : Vacuum A r 1 R b)
variable (p : I → ℝ) (q : RatioGas.Control A r p 1 R)
    (f : Finset I → ℂ) {C : ℝ} (hc : 0 ≤ C)
    (estimate : ∀ v, ‖f v‖ ≤ C * ∏ i ∈ v, p i)

def raised (R : ℝ) (i : I) := p i * Real.exp (2*R*(A i).card)

include q in
theorem raised_nn (i : I) : 0 ≤ raised A p R i :=
  mul_nonneg (q.2.2.1 _) (Real.exp_nonneg _)

include q in
theorem raised_sum :
    Summable (RatioGas.bill A S (raised A p R)) ∧
      (∑' u, RatioGas.bill A S (raised A p R) u) ≤ Real.exp (R*S.card) := by
  refine RatioGas.complete A S _ (raised_nn A p q) q.1.le (R:=R) ?_
    (by rw [add_comm]; exact Real.add_one_le_exp _)
  intro z K v
  refine le_trans ?_ (q.2.2.2 z K v)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [raised,RatioGas.cost,mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (q.2.2.1 i)
  have e := absorb q.2.1 (A i)
  have n : 0 ≤ R*(A i).card := mul_nonneg q.1.le (Nat.cast_nonneg _)
  exact Real.exp_le_exp.mpr (by linarith only [e,n])

def extra (R : ℝ) (u : Finset I) :=
  RatioGas.bill A S (raised A p R) u - if u = ∅ then 1 else 0

include q in
theorem extra_sum :
    Summable (extra A S p R) ∧ (∑' u, extra A S p R u) ≤ Real.exp (R*S.card)-1 := by
  have h := raised_sum A S p q
  have e := h.1.hasSum.sub (hasSum_ite_eq (∅ : Finset I) (1:ℝ))
  exact ⟨e.summable,e.tsum_eq.le.trans (sub_le_sub h.2 le_rfl)⟩

include q in
theorem extra_nn (u : Finset I) : 0 ≤ extra A S p R u := by
  by_cases he : u = ∅
  · simp [he,extra,RatioGas.bill,attached]
  rw [extra,if_neg he,sub_zero]
  exact RatioGas.nonneg A S _ (raised_nn A p q) _

end
end XuGap.RootedRatios
#print axioms XuGap.RootedRatios.raised
#print axioms XuGap.RootedRatios.raised_nn
#print axioms XuGap.RootedRatios.raised_sum
#print axioms XuGap.RootedRatios.extra
#print axioms XuGap.RootedRatios.extra_sum
#print axioms XuGap.RootedRatios.extra_nn
