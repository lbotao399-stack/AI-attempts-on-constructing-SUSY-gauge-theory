import TargetPlaneJets.Polynomial

/-! Doubled physical dimensions avoid rounding the current weight. Floor only after computing the total. The divergence slot and a merged incident block use the same budget convention. -/

namespace TargetPlaneJets
noncomputable section
open scoped ContDiff
open Finset
variable {d r : ℕ}
variable {J : Type*}

def shiftedWeight (Δ : J → ℤ) (level : J → ℕ) (S : Finset J) :=
  8 + ∑ i ∈ S, (Δ i + 4 * (level i : ℤ) - 8)

def budget (Δ : J → ℤ) (level : J → ℕ) (S : Finset J) (s : ℤ) :=
  (shiftedWeight Δ level S + s) / 2

theorem level_rule (Δ : J → ℤ) (level : J → ℕ) {A : Finset J} {s D : ℤ} {k e : ℕ}
    (h : 8 + ∑ i ∈ A, (Δ i - 8) + s = D + 2*(k:ℤ) + 4*(e:ℤ)) :
    D + 4*((∑ i ∈ A, level i) + e : ℕ) + 2*(k:ℤ) = shiftedWeight Δ level A + s := by
  unfold shiftedWeight
  simp only [show ∀ i : J, Δ i+4*(level i:ℤ)-8 = (Δ i-8)+4*(level i:ℤ) from
    fun i => by ring,Finset.sum_add_distrib,← Finset.mul_sum,Nat.cast_add,Nat.cast_sum]
  omega

theorem merge_budget [DecidableEq J] (Δ : J → ℤ) (level : J → ℕ) {I A : Finset J} (a : A ⊆ I)
    {s D : ℤ} {j k : ℕ} (h : D + 4*(j:ℤ) + 2*(k:ℤ) = shiftedWeight Δ level A + s) :
    (D + 4*(j:ℤ) + ∑ i ∈ I \ A, (Δ i + 4*(level i:ℤ) - 8))/2 =
    budget Δ level I s - (k:ℤ) := by
  have t := Finset.sum_sdiff a (f:=fun i => Δ i + 4*(level i:ℤ) - 8)
  unfold budget shiftedWeight
  unfold shiftedWeight at h
  omega

theorem divergence_budget (w s : ℤ) (l : ℕ) :
    (w + 6 + s - 2*(l:ℤ) - 8)/2 = (w+s)/2 - ((1+l:ℕ):ℤ) := by omega

end
end TargetPlaneJets

#print axioms TargetPlaneJets.shiftedWeight
#print axioms TargetPlaneJets.budget
#print axioms TargetPlaneJets.level_rule
#print axioms TargetPlaneJets.merge_budget
#print axioms TargetPlaneJets.divergence_budget
