import OrderedIndex.Relative
import OrderedIndex.Exactly

/-! A sufficient construction at the level of the family of ordered fields. All later uses of a map must use this same map. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open LatticeGap LatticeDag LatticeDag.Ordered LatticeDag.Compact LatticeDag.BoundsSplit
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeCharacter MeasureTheory
open LatticeDag.FieldNodes LatticeDag.Xi PairedWords
open LatticeGap.Xi
open LatticeDag.OneMap LatticeDag.Symmetry
namespace OrderedIndex

theorem supply (P : Programme) (n₀ : ℕ) (R : ℕ → Renormalization P.tr) (Z : Submodule ℂ Fam) (Zrefl : ∀ μ, ∀ F ∈ Z, frefl μ F ∈ Z)
    (stable : ∀ F ∈ Z, familyQuarter F ∈ Z)
    (refl : ∀ n, n₀ ≤ n → ∀ μ, ∀ V ∈ Label.dim n, fam (R n) (lrefl μ V) - frefl μ (fam (R n) V) ∈ Z)
    (quarter : ∀ n, n₀ ≤ n → commutesMod (R n) n Z)
    (older : ∀ n, n₀ ≤ n → ∀ V ∈ Label.dim n, ∃ W ∈ Label.dim n, fam (R (n + 1)) V - fam (R n) W ∈ Z) :
    ∃ S, Universal n₀ R Z S ∧
      ∀ o : Ordered.Fields P, o.R0 = S → ∀ G : Set Label,
        (Relative o G ↔ ChargeTwo P G (remainder S)) ∧ (Escape P.tr → Relative o G) := by
  obtain ⟨S,u⟩ := consistent n₀ R Z Zrefl stable refl quarter older
  refine ⟨S,u,?_⟩
  intro o e G
  have a : Late o.R0 G := e.symm ▸ u.aligned.late G
  exact ⟨by rw [Relative.matched a,e],Relative.of_escape a⟩

end OrderedIndex

#print axioms OrderedIndex.supply
