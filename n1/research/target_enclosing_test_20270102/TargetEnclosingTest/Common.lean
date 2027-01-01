import TargetEnclosingTest.Motion

/-! Take one time buffer and one bound for all sublists before choosing the centers, their split, the translation, or a product. Distinct labels at the same point remain distinct. -/

namespace TargetEnclosingTest
noncomputable section
open GoT Filter Topology
open scoped SchwartzMap LineDeriv ContDiff
local notation "I4" => Fin 4
local notation "Tst" => GoT.Test
variable {J : Type*} [Fintype J]
theorem smaller {c t : ℝ} (b : Covers J t) (l : c ≤ t) : Covers J c := by
  intro r p x y z
  obtain ⟨i,h⟩ := b r p x y z
  exact ⟨i,fun j => (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right l p.le) (by norm_num : (0:ℝ) ≤ 4)).trans (h j)⟩

theorem larger {c D C B : ℝ} (h : Price J D c B) (e : B ≤ C) : Price J D c C := by
  intro A x a r p l m Θ R o L b t
  exact (h A x a r p l m Θ R o L b t).trans (by gcongr)

theorem common (J : Type*) [Fintype J] {D : ℝ} (h : 0 ≤ D) :
    ∃ c B : ℝ, 0 < c ∧ c ≤ 1/16 ∧ 0 ≤ B ∧
      ∀ S : Finset J, Covers (↥S) c ∧ Price (↥S) D c B := by
  classical
  choose v a b w using fun S : Finset J => covers (↥S)
  obtain ⟨U,_,q⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
  have m (S : Finset J) : Covers (↥S) (v U) :=
    smaller (w S) (q S (Finset.mem_univ _))
  choose B e l using fun S => price _ h (m S) (a U)
  obtain ⟨V,_,g⟩ := Finset.exists_max_image Finset.univ B Finset.univ_nonempty
  exact ⟨v U,B V,a U,b U,e V,fun S => ⟨m S,larger (l S) (g _ (Finset.mem_univ _))⟩⟩

open scoped Classical
def cut (A S : Finset J) : Finset (↥S) := Finset.univ.filter fun i => i.val ∈ A

def subcenters (x : J → E4) (S : Finset J) (i : ↥S) : E4 := x i.val

omit [Fintype J] in
theorem same_cut {x : J → E4} {g : ℝ} {a : I4} {A : Finset J}
    (h : Split x g a A) {S : Finset J}
    (t : (cut A S).Nonempty) (u : ∃ v, v ∉ cut A S) :
    Split (subcenters x S) g a (cut A S) := by
  refine ⟨t,u,?_⟩
  intro i hi j hj
  exact h.2.2 _ (Finset.mem_filter.mp hi).2 j.val
    (fun e => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩))

end
end TargetEnclosingTest

#print axioms TargetEnclosingTest.smaller
#print axioms TargetEnclosingTest.larger
#print axioms TargetEnclosingTest.common
#print axioms TargetEnclosingTest.cut
#print axioms TargetEnclosingTest.subcenters
#print axioms TargetEnclosingTest.same_cut
