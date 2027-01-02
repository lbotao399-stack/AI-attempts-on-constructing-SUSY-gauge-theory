import Guarded.Window

/-! All represented fine stencil links around old arguments and both ends of path links occur in the ordered list. The list and query are determined by the site and path record alone. -/
namespace XuGap.Guarded
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
variable {l m : ℕ} [NeZero l] [NeZero m] (o : Index)
variable {J Seed : Type} [Fintype J]
    (links : J ↪ ActualFiniteSU2OverlapU01.Link (l*m))
    (H b : ℕ) (s : Finset (Site (l*m)))

open RetainedPaths
variable {d : ℕ} (X : Fin d → ActualFiniteSU2OverlapU01.Site (l*m))
    (D : Fin d → chains (l*m)) (a : ℕ)

theorem old_guard {x : Site (l*m)} (hx : x ∈ s) (j : J)
    (h : nativeSupDist (parent l m o x) (parent l m o (anchor (links j).1)) ≤ H*b) :
    j ∈ (window o links H b (attached s X D a)).guards :=
  (guards_iff _ _ _ _ _ j).mpr (mask_window o H hx h)

theorem path_guard (hb : 0 < b) (u : ActualFiniteSU2OverlapU01.Link (l*m))
    (hu : covers X a D u.1) (j : J)
    (h : nativeSupDist (parent l m o (anchor u.1)) (parent l m o (anchor (links j).1)) ≤ H*b ∨
      nativeSupDist (parent l m o (anchor (ActualFiniteSU2OverlapU01.advance u.1 u.2)))
        (parent l m o (anchor (links j).1)) ≤ H*b) :
    j ∈ (window o links (H+1) b (attached s X D a)).guards :=
  (guards_iff _ _ _ _ _ j).mpr (link_window (l := u) o H hb hu h)

theorem whole_record {d' : ℕ}
    (Y : Fin d' → ActualFiniteSU2OverlapU01.Site (l*m)) (E : Fin d' → chains (l*m))
    (e : Fin d ≃ Fin d') (loc : ∀ i, X i = Y (e i)) (path : ∀ i, D i = E (e i)) :
    window o links H b (attached s X D a) = window o links H b (attached s Y E a) := by
  apply congrArg (window o links H b)
  ext x
  simp only [attached,Finset.mem_union,Finset.mem_biUnion,Finset.mem_univ,true_and]
  apply or_congr_right
  simp only [loc,path]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨e i,h⟩
  · rintro ⟨i,h⟩
    exact ⟨e.symm i,by rwa [e.apply_symm_apply]⟩

end
end XuGap.Guarded
#print axioms XuGap.Guarded.old_guard
#print axioms XuGap.Guarded.path_guard
#print axioms XuGap.Guarded.whole_record
