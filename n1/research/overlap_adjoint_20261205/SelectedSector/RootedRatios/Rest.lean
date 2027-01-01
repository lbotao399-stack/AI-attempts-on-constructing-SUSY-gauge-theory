import RootedRatios.Identity

/-! Isolate the empty attached selection and bound the remainder by any summable majorant for the nonempty rows. -/
namespace XuGap.RootedRatios
noncomputable section
open scoped BigOperators

open RatioGas (attached)
open IndependentRatios (Separated)
open scoped Classical
variable {I X : Type} [DecidableEq X] (A : I → Finset X) (S : Finset X)
    {u v : Finset I} {i j : I}
variable (D : Finset X) (f b : Finset I → ℂ)

def rest (u : Finset I) :=
  if u = ∅ then 0 else row A S D f b u

theorem rest_sum (read : ∀ i, (A i).Nonempty) (e : Separated A S f b)
    (h : Summable f) (k : Summable b) :
    HasSum (rest A S D f b) (total A D f - f ∅ * total A (D ∪ S) b) := by
  have j : rest A S D f b = fun u =>
      row A S D f b u - (if u = ∅ then f ∅ * total A (D ∪ S) b else 0) := by
    funext u
    by_cases p : u = ∅
    · simp [p,rest,row,RatioGas.attached]
    simp [rest,p]
  rw [j]
  exact (identity A S D f b read e h k).sub (hasSum_ite_eq _ _)

theorem compare {L : Type} {v : L → ℂ} {w : L → ℝ} {x : ℂ} {R : ℝ} (h : HasSum v x)
    (u : Summable w) (e : ∀ i, ‖v i‖ ≤ w i) (c : (∑' i, w i) ≤ R) : ‖x‖ ≤ R := by
  rw [← h.tsum_eq]
  exact (norm_tsum_le_tsum_norm h.summable.norm).trans
    ((h.summable.norm.tsum_le_tsum e u).trans c)

theorem vac_sep (e : Separated A ∅ b b) : Separated A S b b := by
  intro u v h d
  apply e u v h
  rw [Finset.union_empty]
  exact (Finset.disjoint_union_left.mp d).1

end
end XuGap.RootedRatios
#print axioms XuGap.RootedRatios.rest
#print axioms XuGap.RootedRatios.rest_sum
#print axioms XuGap.RootedRatios.compare
#print axioms XuGap.RootedRatios.vac_sep
