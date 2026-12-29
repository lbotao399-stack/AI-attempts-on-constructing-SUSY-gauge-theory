import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.CellPairs
set_option maxHeartbeats 1000000


/-!
Tie-breaking for the clamped nearest-neighbor graph, including
repeated positions. Bad two-cycles in each block cost at most
one charge per disjoint pair of vertices.
-/

variable {ι : Type*} [LinearOrder ι]

theorem short_cycle (distance : ι → ι → ℝ) (next : ι → ι)
    (symm : ∀ i j, distance i j = distance j i)
    (best : ∀ i j, i ≠ j → distance i (next i) ≤ distance i j)
    (tie : ∀ i j, i ≠ j → distance i (next i) = distance i j → next i ≤ j)
    {start middle : ι} (step : next start = middle) (diff : middle ≠ start)
    (minimal : start ≤ next middle)
    (short : distance start (next start) ≤ distance middle (next middle)) :
    next middle = start := by
  have a := best middle start diff
  rw [symm middle start] at a
  rw [step] at short
  have close := le_antisymm a short
  rw [symm start middle] at close
  have unique := tie middle start diff close
  exact le_antisymm unique minimal

theorem mutual_count (next : ι → ι) (s : Finset ι)
    (head : Finset ι)
    (block : ∀ i ∈ head, i ∈ s ∧ next i ∈ s)
    (forward : ∀ i ∈ head, i < next i)
    (reverse : ∀ i ∈ head, next (next i) = i) :
    head.card ≤ s.card / 2 := by
  have inj : Set.InjOn next (head : Set ι) := by
    intro i hi j hj h
    exact (reverse i hi).symm.trans ((congrArg next h).trans (reverse j hj))
  have sep : Disjoint head (head.image next) := by
    rw [Finset.disjoint_left]
    intro i hi h
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
    have q := forward _ hi
    rw [reverse _ hj] at q
    exact (not_lt_of_ge (forward _ hj).le) q
  have contained : head ∪ head.image next ⊆ s := by
    intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · exact (block i h).1
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
    exact (block j hj).2
  have k := Finset.card_le_card contained
  rw [Finset.card_union_of_disjoint sep, Finset.card_image_of_injOn inj] at k
  omega

#print axioms Overlap.CellPairs.short_cycle
#print axioms Overlap.CellPairs.mutual_count

end Overlap.CellPairs
