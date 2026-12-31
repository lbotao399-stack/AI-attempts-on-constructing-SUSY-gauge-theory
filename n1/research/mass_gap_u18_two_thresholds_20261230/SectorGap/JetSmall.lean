import SectorGap.JetBest
import LatticeDag.Split.Charges.List

/-!
# All low coefficients stay literally fixed

For a pair of gluinos through weight eleven, at most two derivative
directions occur in total. Either order of two distinct directions
can be accommodated.
-/

noncomputable section
open LatticeGap LatticeGap.Xi LatticeDag.Symmetry
open SectorGap.LocalOrder.Blocks
namespace SectorGap.LocalOrder.Jets

theorem two_directions (d : Dirs) (h : d.length ≤ 2) : Common d [] := by
  have m : ∀ d : Dirs, d.length ≤ 2 →
      d = canonical d ∨ d = chain axes.reverse (fun i => d.count i) := by
    rintro (_|⟨i,_|⟨j,_|⟨k,t⟩⟩⟩) d
    · exact Or.inl rfl
    · exact Or.inl (List.perm_singleton.mp (canonical_perm [i])).symm
    · exact (show ∀ i j : Fin 4, [i,j] = canonical [i,j] ∨
        [i,j] = chain axes.reverse (fun t => [i,j].count t) by decide) i j
    · simp at d
  rcases m d h with a|a
  · exact ⟨axes,List.Perm.refl _,a,rfl⟩
  exact ⟨axes.reverse,List.reverse_perm _,a,rfl⟩

theorem short_pair (d f : Dirs) (h : d.length + f.length ≤ 2) : Common d f := by
  by_cases k : f = []
  · subst f; exact two_directions _ (by omega)
  by_cases u : d = []
  · subst d
    obtain ⟨r,p,a,b⟩ := two_directions f (by omega)
    exact ⟨r,p,b,a⟩
  have t := List.length_pos_iff.mpr k
  have s := List.length_pos_iff.mpr u
  obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp (show d.length = 1 by omega)
  obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp (show f.length = 1 by omega)
  exact ⟨axes,List.Perm.refl _,(List.perm_singleton.mp (canonical_perm [i])).symm,
    (List.perm_singleton.mp (canonical_perm [j])).symm⟩

theorem grouped_small {l : List Factor} (h : wordWeight l ≤ 11) : Wick.Grouped l := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons p l ih =>
    change p.1.weight + wordWeight l ≤ 11 at h
    refine List.pairwise_cons.mpr ⟨?_,ih (by omega)⟩
    intro q hq
    have u := Wick.letter_bound hq
    rcases p with ⟨(_|⟨d,i⟩),a⟩ <;> rcases q with ⟨(_|⟨f,j⟩),b⟩ <;> try exact trivial
    simp only [Letter.weight] at u h
    exact short_pair d f (by omega)

theorem grouped_low {k : ℕ} (b : k ≤ 11) : rawDim k ≤ Wick.groupedSpace := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l,_,e,rfl⟩
  exact Submodule.subset_span ⟨l,grouped_small (e.trans b),rfl⟩

theorem best_low {k : ℕ} {P : Raw} (b : k ≤ 11) (h : P ∈ rawDim k) : best P = P :=
  best_fixed (grouped_low b h)

theorem best_plus : best plusRaw = plusRaw :=
  best_low (by decide : 6 ≤ 11) LatticeDag.NameList.plusRaw_dim.1

end SectorGap.LocalOrder.Jets

#print axioms SectorGap.LocalOrder.Jets.short_pair
#print axioms SectorGap.LocalOrder.Jets.grouped_small
#print axioms SectorGap.LocalOrder.Jets.best_low
#print axioms SectorGap.LocalOrder.Jets.best_plus
