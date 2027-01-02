import ExactContacts.Translations

/-!
# A fixed volume fraction of disjoint translates for any finite support
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

def Apart (s : Finset (Link n)) (T : Finset (Site n)) :=
  (T : Set (Site n)).Pairwise fun z w => Disjoint (displaced s z) (displaced s w)

theorem packing (s : Finset (Link n)) :
    ∃ T : Finset (Site n), Apart s T ∧ n^4 ≤ T.card * (s.card^2+1) := by
  classical
  have g : ∃ T : Finset (Site n), Apart s T ∧ ∀ W : Finset (Site n), Apart s W → W.card ≤ T.card := by
    let A := Finset.univ.filter (Apart s)
    have u : A.Nonempty := ⟨∅, by simp [A,Apart]⟩
    obtain ⟨T,t,h⟩ := Finset.exists_max_image A Finset.card u
    exact ⟨T,(Finset.mem_filter.mp t).2,fun W w => h W (Finset.mem_filter.mpr ⟨Finset.mem_univ _,w⟩)⟩
  obtain ⟨T,t,h⟩ := g
  have b : Finset.univ ⊆ T.biUnion (cover s) := by
    intro w _
    by_contra f
    have a (z) (z₀ : z ∈ T) : w ∉ cover s z := fun m => f (Finset.mem_biUnion.mpr ⟨z,z₀,m⟩)
    have r : w ∉ T := fun y => a w y (Finset.mem_insert_self _ _)
    have e : Apart s (insert w T) := by
      unfold Apart
      rw [Finset.coe_insert,Set.pairwise_insert_of_symmetric
        (show Symmetric (fun z w => Disjoint (displaced s z) (displaced s w)) from
          fun _ _ v => v.symm)]
      exact ⟨t,fun z z₀ _ => (far_disjoint (a z z₀)).symm⟩
    have m := h _ e
    rw [Finset.card_insert_of_not_mem r] at m
    omega
  refine ⟨T,t,?_⟩
  have v : (Finset.univ : Finset (Site n)).card = n^4 := by simp [Site]; ring
  rw [←v]
  refine ((Finset.card_le_card b).trans Finset.card_biUnion_le).trans ?_
  exact Finset.sum_le_card_nsmul _ _ _ (fun z _ => cover_card s z)

theorem apart_unique {s : Finset (Link n)} {T : Finset (Site n)} (w : Apart s T)
    {z y : T} {l : Link n} (a : l ∈ displaced s z) (b : l ∈ displaced s y) : z = y := by
  apply Subtype.ext
  by_contra p
  exact Finset.disjoint_left.mp (w z.property y.property p) a b

end ExactContacts.Fluctuation
