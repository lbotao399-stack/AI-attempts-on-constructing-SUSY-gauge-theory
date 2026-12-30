import SectorFourth.Pfaffian

/-! Restriction of the covariance and complex conjugation commute with the recursion. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped ComplexConjugate
variable {α β : Type} {K : α → α → ℂ}

theorem wick_map (f : α → β) (G : β → β → ℂ) (l : List α) :
    wickValue G (l.map f) = wickValue (fun a b => G (f a) (f b)) l := by
  cases hL : l with
  | nil => simp only [List.map_nil, wick_nil]
  | cons a w =>
    have e : (w.map f).length = w.length := List.length_map f
    rw [List.map_cons, wick_cons, wick_cons, ← Equiv.sum_comp
      (finCongr e.symm)]
    apply Finset.sum_congr rfl
    intro i _
    change (-1:ℂ)^i.val * G (f a) ((w.map f)[i.val]'(by simp)) *
      wickValue G ((w.map f).eraseIdx i.val) = _
    rw [List.eraseIdx_map, List.getElem_map, wick_map f G (w.eraseIdx i)]
    rfl
termination_by l.length
decreasing_by simp only [List.length_cons]; exact Nat.lt_succ_of_le (List.length_eraseIdx_le _ _)

theorem wick_conj (K : α → α → ℂ) (l : List α) :
    wickValue (fun a b => conj (K a b)) l = conj (wickValue K l) := by
  cases hL : l with
  | nil => rw [wick_nil, wick_nil, map_one]
  | cons a w =>
    rw [wick_cons, wick_cons, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [wick_conj K (w.eraseIdx i), map_mul, map_mul, map_pow, map_neg, map_one]
termination_by l.length
decreasing_by simp only [List.length_cons]; exact Nat.lt_succ_of_le (List.length_eraseIdx_le _ _)

#print axioms SectorFourth.wick_map
#print axioms SectorFourth.wick_conj

end SectorFourth
end
