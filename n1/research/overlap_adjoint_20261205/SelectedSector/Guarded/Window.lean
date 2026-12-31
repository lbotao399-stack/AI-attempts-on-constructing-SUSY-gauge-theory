import Guarded.Location
import Guarded.Record

/-! One ordered list of non-tree Gaussian links for the whole decorated fine support. Keep the full 600b remoteness margin on the torus. -/
namespace XuGap.Guarded
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
variable {l m : ℕ} [NeZero l] [NeZero m] (o : Index)
variable {J Seed : Type} [Fintype J]
    (links : J ↪ ActualFiniteSU2OverlapU01.Link (l*m))
    (H b : ℕ) (s : Finset (Site (l*m)))

def window : Record (Site m) J where
  guards := (Finset.univ.filter fun j =>
    parent l m o (anchor (links j).1) ∈ thick l m o H b s).toList
  query := thick l m o (H+600) b s

theorem guards_iff (j : J) :
    j ∈ (window o links H b s).guards ↔
      parent l m o (anchor (links j).1) ∈ thick l m o H b s := by
  simp [window]

theorem margin {x y : Site m} (hx : x ∈ thick l m o H b s) (hy : nativeSupDist x y ≤ 600*b) :
    y ∈ (window o links H b s).query := by
  obtain ⟨u,hu,h⟩ := mem_region.mp hx
  refine mem_region.mpr ⟨u,hu,?_⟩
  rw [Nat.add_mul]
  exact (distance_add u x y).trans (Nat.add_le_add h hy)

theorem within (j : J) (a : j ∈ (window o links H b s).guards) :
    (links.trans (location l m o) j).1 ∈ (window o links H b s).query :=
  margin o links H b s ((guards_iff _ _ _ _ _ _).mp a)
    ((distance_self _).trans_le (Nat.zero_le _))

theorem separated (blocked : Seed → Finset (Site m))
    (ok : remote blocked (window o links H b s))
    {x : Site m} (hx : x ∈ thick l m o H b s)
    (a : Seed) (y : Site m) (hy : y ∈ blocked a) :
    600*b < nativeSupDist x y :=
  lt_of_not_ge fun u => Finset.disjoint_left.mp (ok a) (margin o links H b s hx u) hy

end
end XuGap.Guarded
#print axioms XuGap.Guarded.window
#print axioms XuGap.Guarded.guards_iff
#print axioms XuGap.Guarded.margin
#print axioms XuGap.Guarded.within
#print axioms XuGap.Guarded.separated
