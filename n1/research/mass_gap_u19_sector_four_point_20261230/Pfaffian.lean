import Mathlib

/-! Ordered Gaussian pairing, expanding against the first letter with the fermionic sign. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped ComplexConjugate
variable {α β : Type} {K : α → α → ℂ}

def wickValue (K : α → α → ℂ) : List α → ℂ
  | [] => 1
  | a :: l => ∑ j : Fin l.length, (-1:ℂ)^j.val * K a l[j] * wickValue K (l.eraseIdx j)
termination_by l => l.length
decreasing_by simp_wf; exact Nat.lt_succ_of_le (List.length_eraseIdx_le _ _)

theorem wick_nil (K : α → α → ℂ) : wickValue K [] = 1 := by
  rw [wickValue]

theorem wick_cons (K : α → α → ℂ) (x : α) (l : List α) :
    wickValue K (x :: l) = ∑ j : Fin l.length,
      (-1:ℂ)^j.val * K x l[j] * wickValue K (l.eraseIdx j) := by
  rw [wickValue]

theorem wick_limit {K' : ℕ → α → α → ℂ}
    (h : ∀ a b, Tendsto (fun n => K' n a b) atTop (𝓝 (K a b))) (l : List α) :
    Tendsto (fun n => wickValue (K' n) l) atTop (𝓝 (wickValue K l)) := by
  cases l with
  | nil => simp only [wick_nil]; exact tendsto_const_nhds
  | cons x l =>
    simp only [wick_cons]
    exact tendsto_finset_sum _ fun j _ =>
      ((h _ _).const_mul _).mul (wick_limit h (l.eraseIdx j))
termination_by l.length
decreasing_by simp_wf; exact Nat.lt_succ_of_le (List.length_eraseIdx_le _ _)

#print axioms SectorFourth.wickValue
#print axioms SectorFourth.wick_nil
#print axioms SectorFourth.wick_cons
#print axioms SectorFourth.wick_limit

end SectorFourth
end
