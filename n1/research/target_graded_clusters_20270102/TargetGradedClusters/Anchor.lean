import TargetGradedClusters.Relative
import TargetGradedClusters.Rapid

/-! Anchor the first label. The other n labels have exactly 4n independent integer translation coordinates. -/

namespace TargetGradedClusters
noncomputable section
open Filter Topology
open scoped SchwartzMap ContDiff
open Step16Joint
open Finset TargetEnclosingTest
variable {n : ℕ} {V : Type*}
def diam (x : Fin (n+1) → GoT.E4) : ℝ :=
  univ.sup' (show (univ : Finset (Fin (n+1) × Fin (n+1))).Nonempty from
    ⟨(0,0),mem_univ _⟩) (fun a => dist (x a.1) (x a.2))

theorem le_diam (x : Fin (n+1) → GoT.E4) (i j : Fin (n+1)) : dist (x i) (x j) ≤ diam x :=
  le_sup' (f:=fun a : Fin (n+1) × Fin (n+1) => dist (x a.1) (x a.2)) (mem_univ (i,j))

theorem diam_nonneg (x : Fin (n+1) → GoT.E4) : 0 ≤ diam x :=
  dist_nonneg.trans (le_diam x 0 0)

theorem diam_cases (x : Fin (n+1) → GoT.E4) : diam x = 0 ∨ Diameter x (diam x) := by
  rcases (diam_nonneg x).eq_or_lt with h|h
  · exact Or.inl h.symm
  obtain ⟨⟨i,j⟩,_,r⟩ := exists_mem_eq_sup' (s := univ)
    (show (univ : Finset (Fin (n+1) × Fin (n+1))).Nonempty from ⟨(0,0),mem_univ _⟩)
    (fun a => dist (x a.1) (x a.2))
  exact Or.inr ⟨h,le_diam x,i,j,r.le⟩

abbrev Index (n : ℕ) := Fin (4*n) → ℤ

def arrangement (o : GoT.E4) (z : Index n) : Fin (n+1) → GoT.E4 :=
  Fin.cons o (fun i => o + translationCenter n z i)

theorem lower (o : GoT.E4) (z : Index n) :
    (radius z : ℝ) ≤ diam (arrangement o z) := by
  apply (radius_le_center n z).trans
  rw [pi_norm_le_iff_of_nonneg (diam_nonneg _)]
  intro i
  simpa [arrangement,dist_eq_norm] using le_diam (arrangement o z) i.succ 0

end
end TargetGradedClusters

#print axioms TargetGradedClusters.diam
#print axioms TargetGradedClusters.le_diam
#print axioms TargetGradedClusters.diam_nonneg
#print axioms TargetGradedClusters.diam_cases
#print axioms TargetGradedClusters.Index
#print axioms TargetGradedClusters.arrangement
#print axioms TargetGradedClusters.lower
