import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Powerset

/-! Finite terminal occurrence read. The actual upstream generator
supplies occurrences, their forced parent (if any), and the signed
ordered leaf contraction. Unmarked forced choices are never divided
out. This narrow file does not supply that physical generator. -/
noncomputable section
open scoped BigOperators
namespace LatticeGap.ActualTerminalForcedOccurrenceRead948
variable {ι Γ Λ V W : Type*} [DecidableEq ι] [DecidableEq Γ]
  [DecidableEq Λ] [DecidableEq V] [Fintype Λ] [AddCommMonoid W]

def markedParents (parent : ι → Option Γ) (T : Finset ι) : Finset Γ :=
  T.biUnion (fun e => match parent e with | none => ∅ | some g => {g})

def markerComplete (labels : ι → Finset Λ) (T : Finset ι) : Prop :=
  T.toSet.PairwiseDisjoint labels ∧ T.biUnion labels = Finset.univ

def compatible (parent : ι → Option Γ) (X D : Γ → Finset V)
    (Bad : Finset V) (T : Finset ι) (U : Finset Γ) : Prop :=
  (∀ a ∈ T, ∀ b ∈ T, ∀ g, parent a = some g → parent b = some g → a = b) ∧
  Disjoint (markedParents parent T) U ∧
  (markedParents parent T ∪ U).toSet.PairwiseDisjoint X ∧
  (∀ g ∈ markedParents parent T ∪ U, D g = Bad ∩ X g ∧ (D g).Nonempty) ∧
  (markedParents parent T ∪ U).biUnion D = Bad

def read (labels : ι → Finset Λ) (parent : ι → Option Γ)
    (X D : Γ → Finset V) (Bad : Finset V)
    (G : Finset Γ) (leaf : Finset ι → Finset Γ → W) (T : Finset ι) : W := by
  classical
  exact if markerComplete labels T then
    ∑ U ∈ G.powerset, if compatible parent X D Bad T U then leaf T U else 0
    else 0

omit [DecidableEq ι] in
theorem read_nonzero_degree (labels : ι → Finset Λ) (parent : ι → Option Γ)
    (X D : Γ → Finset V) (Bad : Finset V)
    (G : Finset Γ) (leaf : Finset ι → Finset Γ → W) (T : Finset ι)
    (h : read labels parent X D Bad G leaf T ≠ 0) :
    ∑ e ∈ T, (labels e).card = Fintype.card Λ := by
  classical
  have hc : markerComplete labels T := by
    by_contra hnot
    exact h (by simp [read, hnot])
  have hd := Finset.card_biUnion hc.1
  rw [hc.2, Finset.card_univ] at hd
  exact hd.symm

/-- Positive complementary-packing cost, without any physical vacuum quotient. -/
def complementWeight (parent : ι → Option Γ) (X D : Γ → Finset V)
    (Bad : Finset V) (G : Finset Γ) (b : Γ → ℝ) (T : Finset ι) : ℝ := by
  classical
  exact ∑ U ∈ G.powerset, if compatible parent X D Bad T U then
    ∏ g ∈ U, b g else 0

omit [DecidableEq ι] in
theorem unmarked_complement_bound
    (parent : ι → Option Γ) (X D : Γ → Finset V) (Bad : Finset V)
    (G : Finset Γ) (T : Finset ι) (b : Γ → ℝ)
    (hb : ∀ g, 0 ≤ b g) :
    complementWeight parent X D Bad G b T ≤ ∏ g ∈ G, (1+b g) := by
  classical
  unfold complementWeight
  calc
    _ ≤ ∑ U ∈ G.powerset, ∏ g ∈ U, b g := by
      apply Finset.sum_le_sum
      intro U hU
      by_cases hv : compatible parent X D Bad T U
      · simp [hv]
      · simp only [hv, if_false]
        exact Finset.prod_nonneg fun g _ => hb g
    _ = _ := by rw [Finset.prod_one_add]

#print axioms LatticeGap.ActualTerminalForcedOccurrenceRead948.read_nonzero_degree
#print axioms LatticeGap.ActualTerminalForcedOccurrenceRead948.unmarked_complement_bound
end LatticeGap.ActualTerminalForcedOccurrenceRead948
