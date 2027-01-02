import TargetThinVolume.Degrees

/-! The two singleton dimensions may differ. A split costs exactly the sum of the singleton charges. This also gives a converse at the weight level. -/

namespace TargetThinVolume
noncomputable section
open Finset
open scoped BigOperators
variable {k : ℕ} {w M ρ : ℝ} {s t : Finset (Fin k)}
theorem two_iff (d : Finset (Fin 2) → ℝ) (e : d univ = w) :
    ready d w ↔ degree 2 w ≤ charge d {0} + charge d {1} := by
  constructor
  · rintro ⟨a,h,b⟩
    rw [← b,Fin.sum_univ_two]
    exact add_le_add (by simpa using h {0}) (by simpa using h {1})
  · intro z
    let a : Fin 2 → ℝ := fun i =>
      charge d {i} - (charge d {0} + charge d {1} - degree 2 w) / 2
    have sum : ∑ i, a i = degree 2 w := by
      rw [Fin.sum_univ_two]
      dsimp only [a]
      ring
    refine ⟨a,?_,sum⟩
    intro s
    by_cases b : s = ∅
    · simp [b,charge]
    by_cases f : s = univ
    · rw [f,sum,full_charge d (by decide) e]
    have l := card_pos.mpr (nonempty_iff_ne_empty.mpr b)
    have u := card_lt_card (ssubset_univ_iff.mpr f)
    rw [card_univ,Fintype.card_fin] at u
    obtain ⟨i,rfl⟩ := card_eq_one.mp (show s.card = 1 by omega)
    rw [sum_singleton]
    exact sub_le_self _ (by linarith)

theorem two (d : Finset (Fin 2) → ℝ) {v : Fin 2 → ℝ}
    (e : d univ = w) (l : ∀ i, d {i} = v i - 1)
    (h : w + 1 ≤ v 0 + v 1) : ready d w := by
  apply (two_iff d e).mpr
  simp only [charge,singleton_ne_empty,if_false,card_singleton,l,degree]
  push_cast
  linarith

end
end TargetThinVolume

#print axioms TargetThinVolume.two_iff
#print axioms TargetThinVolume.two
