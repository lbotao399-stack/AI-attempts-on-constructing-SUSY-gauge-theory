import XuGap.FilledSingle
import XuGap.FilledCap
import XuGap.FilledOrders

/-!
# The analytic inputs kept below the all-cell bound

There is no requirement that the family of entries be finite.
Positive estimates are imposed on arbitrary finite subfamilies
at a root. The indexing types may change between levels.
-/

noncomputable section
open Real
namespace XuGap.Filled

variable {Λ : Type}

structure Sheet (Λ : Type) where
  root : Type
  index : Type
  x : index → Entry Λ
  localSet : root → Set index
  crossSet : root → Set index

variable (D : Sheet Λ)

/-- Sum, then bound uniformly in the root. -/
def Sheet.bound (E : D.root → Set D.index) (r b : ℝ) : Prop :=
  ∀ z, ∀ s : Finset D.index, (↑s : Set D.index) ⊆ E z →
    ∑ i ∈ s, price r 2 (D.x i) ≤ b

theorem Sheet.weaken {E : D.root → Set D.index} {r R a b : ℝ}
    (h : D.bound E R a) (hr : 0 ≤ r) (hr' : r ≤ R) (ha : a ≤ b) :
    D.bound E r b := by
  intro z s hs
  exact (Finset.sum_le_sum fun i _ => price_mono hr hr' le_rfl (D.x i)).trans <|
    (h z s hs).trans ha

/-- Mixed output, including the newly extracted mixed scalars. A
linear term can only come from the mixed input. This estimate uses
the *input* radius, and still has four units of cover on the output. -/
def rawStep (S : Scale) (l : ℕ) (D' : Sheet Λ) (r : ℝ) : Prop :=
  ∀ g q : ℝ, 0 ≤ g → 0 ≤ q → S.P l * (g+q) ≤ 1/2 →
    D'.bound D'.localSet r g → D'.bound D'.crossSet r q →
    ∀ z, ∀ s : Finset D.index, (↑s : Set D.index) ⊆ D.crossSet z →
      ∃ t : Finset ℕ, ∑ i ∈ s, price r 4 (D.x i) ≤ S.T l * q + orders t (S.P l) (g+q)

/-- Every selected mixed term sees at least two groups. The
separation hypothesis counts distinct groups, including groups
with more than one original label. -/
def separated (S : Scale) (l : ℕ) : Prop :=
  ∀ z, ∀ i ∈ D.crossSet z, ∃ m : ℕ, 2 ≤ m ∧
    ((D.x i).labels.card:ℝ) ≤ S.p * m ∧ S.A l * ((m:ℝ) - 1) ≤ (D.x i).cover

/-- Finite-cutoff data. Nothing is assumed on other periods here. -/
structure Inputs [DecidableEq Λ] (S : Scale) (O : Onset S) (Y : ℕ → Sheet Λ)
    (N : ℕ) (G C : ℝ) : Prop where
  hG : 0 ≤ G
  hC : 0 ≤ C
  one : ∀ l ≤ N, ∀ z, ∀ s : Finset (Y l).index, (↑s : Set (Y l).index) ⊆ (Y l).localSet z →
    Singles s (Y l).x G C (S.H l) (S.a l)
  bare : ∀ z, (Y N).crossSet z = ∅
  apart : ∀ l < N, O.start ≤ l → separated (Y l) S l
  hits : ∀ l < N, ∀ r : ℝ, 0 < r → r ≤ 1 → rawStep (Y l) S l (Y (l+1)) r

#print axioms XuGap.Filled.Sheet
#print axioms XuGap.Filled.Sheet.bound
#print axioms XuGap.Filled.Sheet.weaken
#print axioms XuGap.Filled.rawStep
#print axioms XuGap.Filled.separated
#print axioms XuGap.Filled.Inputs

end XuGap.Filled
