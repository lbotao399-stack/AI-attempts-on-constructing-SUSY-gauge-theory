import TargetEnclosingTest.Partials

/-! A consecutive coordinate gap without a distinctness assumption. Minimize height plus the cost of each strictly higher label, below the top. -/

namespace TargetEnclosingTest
noncomputable section
open GoT Filter Topology
open scoped SchwartzMap LineDeriv ContDiff
local notation "I4" => Fin 4
local notation "Tst" => GoT.Test
variable {J : Type*} [Fintype J]
theorem coordinate_gap (v : J → ℝ) (i j : J) (g : ℝ) (p : 0 < g)
    (h : v i < v j) (b : (Fintype.card J - 1 : ℝ)*g ≤ v j - v i) :
    ∃ A : Finset J, A.Nonempty ∧ (∃ u, u ∉ A) ∧
      ∀ z ∈ A, ∀ w ∉ A, g ≤ v z - v w := by
  classical
  let U := fun u => Finset.univ.filter fun t => v u < v t
  have mem (u t : J) : t ∈ U u ↔ v u < v t := by simp [U]
  let T := Finset.univ.filter fun t => v t < v j
  let cost (u : J) := v u + ((U u).card : ℝ)*g
  obtain ⟨u,t,f⟩ := Finset.exists_min_image T cost
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩⟩
  have low := (Finset.mem_filter.mp t).2
  have small : cost u ≤ v j := by
    have t' := f i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩)
    have l : ((U i).card : ℝ)+1 ≤ Fintype.card J := by
      exact_mod_cast Finset.card_lt_univ_of_notMem (s := U i) (x := i) (by simp [mem])
    exact t'.trans (by unfold cost; nlinarith)
  refine ⟨U u,⟨j,(mem u j).mpr low⟩,⟨u,by simp [mem]⟩,?_⟩
  intro z hz w hw
  have uw := le_of_not_gt ((mem u w).not.mp hw)
  have uz := (mem u z).mp hz
  by_cases a : v z < v j
  · have q := f z (Finset.mem_filter.mpr ⟨Finset.mem_univ z,a⟩)
    have l : ((U z).card : ℝ)+1 ≤ (U u).card := by
      have c : U z ⊂ U u := by
        refine ⟨fun t ht => (mem u t).mpr (uz.trans ((mem z t).mp ht)),
          fun k => ?_⟩
        exact (lt_irrefl _) ((mem z z).mp (k hz))
      exact_mod_cast Finset.card_lt_card c
    unfold cost at q
    nlinarith
  · have l : (1 : ℝ) ≤ (U u).card := by
      exact_mod_cast (Finset.card_pos.mpr (show (U u).Nonempty from ⟨z,hz⟩))
    unfold cost at small
    nlinarith

end
end TargetEnclosingTest

#print axioms TargetEnclosingTest.coordinate_gap
