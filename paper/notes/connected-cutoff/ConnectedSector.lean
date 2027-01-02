import Paper.OrderedCumulants
import Mathlib.Algebra.Ring.Parity

/-! # Charge selection in ordered cumulants

The charge determining vanishing is independent of the fermion labels
used for the Koszul sign. Every retained partition keeps its original sign.
-/
namespace Paper.Occupied
open Finset OrderedCumulants

variable {k : ℕ}

private theorem exists_odd_part (charge : Fin k → ℕ) {I : Finset (Fin k)}
    (π : Finpartition I) (hi : Odd (∑ i ∈ I, charge i)) :
    ∃ J ∈ π.parts, Odd (∑ i ∈ J, charge i) := by
  by_contra hn
  apply Nat.not_even_iff_odd.mpr hi
  rw [← π.biUnion_parts,Finset.sum_biUnion π.supIndep.pairwiseDisjoint,even_iff_two_dvd]
  refine Finset.dvd_sum fun J hj => ?_
  exact (Nat.not_odd_iff_even.mp (fun he => hn ⟨J,hj,he⟩)).two_dvd

variable (odd : Fin k → Prop) (M : Finset (Fin k) → ℂ) (charge : Fin k → ℕ)
    (h : ∀ I : Finset (Fin k), Odd (∑ i ∈ I, charge i) → M I = 0)

include h

theorem connected_sector (I : Finset (Fin k)) (hi : Odd (∑ i ∈ I, charge i)) :
    connected odd M I = 0 := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    have hn : I.Nonempty := by
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.sum_empty] at hi
      exact Nat.not_odd_zero hi
    rw [connected_eq odd M hn,h I hi,Finset.sum_eq_zero,sub_zero]
    intro π hp
    obtain ⟨J,hj,ho⟩ := exists_odd_part charge π hi
    have hs : J ⊂ I := by
      refine ⟨π.subset hj,fun hI => (mem_erase.mp hp).1 ?_⟩
      refine le_antisymm le_top ?_
      intro A hA
      rw [mem_singleton.mp (Finpartition.parts_top_subset I hA)]
      exact ⟨J,hj,hI⟩
    rw [Finset.prod_eq_zero hj (ih J hs ho),mul_zero]

/-- Restriction of a signed partition sum to blocks of even total charge. -/
theorem partition_sector {I : Finset (Fin k)} (s : Finset (Finpartition I)) :
    (∑ π ∈ s, sign odd π * ∏ J ∈ π.parts, connected odd M J) =
      ∑ π ∈ s with ∀ J ∈ π.parts, Even (∑ i ∈ J, charge i),
        sign odd π * ∏ J ∈ π.parts, connected odd M J := by
  symm
  refine Finset.sum_filter_of_ne fun π _ hπ J hj => ?_
  by_contra hn
  have hz := connected_sector odd M charge h J (Nat.not_even_iff_odd.mp hn)
  exact hπ (by rw [Finset.prod_eq_zero hj hz,mul_zero])

theorem expand_sector {I : Finset (Fin k)} (hi : I.Nonempty) :
    M I = ∑ π : Finpartition I with ∀ J ∈ π.parts, Even (∑ i ∈ J, charge i),
      sign odd π * ∏ J ∈ π.parts, connected odd M J :=
  (expand odd M hi).trans (partition_sector odd M charge h univ)

theorem connected_eq_sector {I : Finset (Fin k)} (hi : I.Nonempty) :
    connected odd M I = M I -
      ∑ π ∈ (univ : Finset (Finpartition I)).erase ⊤ with
        ∀ J ∈ π.parts, Even (∑ i ∈ J, charge i),
        sign odd π * ∏ J ∈ π.parts, connected odd M J := by
  rw [connected_eq odd M hi,partition_sector odd M charge h]

end Paper.Occupied
