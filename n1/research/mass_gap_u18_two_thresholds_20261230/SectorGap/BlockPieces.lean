import SectorGap.BlockPolynomial

/-!
# The correction retains a subsequence

Every term, including those with many contractions, is an ordered
subword. This controls both scaling and admissibility at later steps.
-/

noncomputable section
open LatticeGap LatticeDag.Symmetry
namespace SectorGap.LocalOrder.Wick

def pieces (l : List Factor) : Submodule ℂ Raw :=
  Submodule.span ℂ {Q | ∃ u, List.Sublist u l ∧ Q = word u}

theorem piece {l u : List Factor} (h : List.Sublist u l) : word u ∈ pieces l :=
  Submodule.subset_span ⟨u,h,rfl⟩

theorem pieces_mono {l u : List Factor} (h : List.Sublist u l) : pieces u ≤ pieces l := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨v,e,rfl⟩
  exact piece (e.trans h)

theorem pieces_prepend {l : List Factor} (p : Factor) {Q : Raw}
    (h : Q ∈ pieces l) : FreeAlgebra.ι ℂ p * Q ∈ pieces (p :: l) := by
  unfold pieces at h
  induction h using Submodule.span_induction with
  | mem P a =>
    obtain ⟨u,e,rfl⟩ := a
    rw [← word_cons]
    exact piece (List.cons_sublist_cons.mpr e)
  | zero => rw [mul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha

theorem pieces_drop (p : Factor) (l : List Factor) :
    erase p (word l) ∈ pieces l := by
  induction l with
  | nil =>
    rw [word_nil,erase,remove_one]
    exact zero_mem _
  | cons q l ih =>
    rw [word_cons,erase_cons]
    exact add_mem (Submodule.smul_mem _ _ (piece (List.sublist_cons_self _ _)))
      (Submodule.smul_mem _ _ (pieces_prepend q ih))

theorem pieces_erase (p : Factor) {l : List Factor} {Q : Raw}
    (h : Q ∈ pieces l) : erase p Q ∈ pieces l := by
  unfold pieces at h
  induction h using Submodule.span_induction with
  | mem P a =>
    obtain ⟨u,e,rfl⟩ := a
    exact pieces_mono e (pieces_drop p u)
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

theorem pieces_build (l : List Factor) : build l ∈ pieces l := by
  induction l with
  | nil => exact piece (List.Sublist.refl [])
  | cons p l ih =>
    exact add_mem (pieces_prepend p ih)
      (pieces_mono (List.sublist_cons_self p l) (pieces_erase p ih))

theorem cost {l u : List Factor} (h : List.Sublist u l) : wordWeight u ≤ wordWeight l := by
  induction h with
  | slnil => exact le_rfl
  | cons p _ ih =>
    simp only [wordWeight,List.map_cons,List.sum_cons] at *
    exact ih.trans (Nat.le_add_left _ _)
  | cons₂ p _ ih =>
    simp only [wordWeight,List.map_cons,List.sum_cons] at *
    exact Nat.add_le_add_left ih _

end SectorGap.LocalOrder.Wick

#print axioms SectorGap.LocalOrder.Wick.pieces_erase
#print axioms SectorGap.LocalOrder.Wick.pieces_build
#print axioms SectorGap.LocalOrder.Wick.cost
