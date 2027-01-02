import RetainedPaths.FiniteBoxes
import GroupedPaths.TableLimit

/-! Absolute summability lets one use a rectangular limit on the occurrence sets. The value of the grouped sum is the original numerical signed table. -/
namespace XuGap.RetainedPaths
noncomputable section
open scoped BigOperators
open SignedRows GroupedPaths
open ActualWickOrderedRecords851 ActualWickRecordCoverage851
  ActualWickLiteralPathExpansion851 ActualWickTablePolynomial851
variable {n : ℕ} {Y : Type} {K : Fin n → Type}
variable (a : ∀ i : Fin n, Y → K i → ℂ) (c : ∀ i j : Fin n, K i → K j → ℂ)

open Filter Topology
variable [Fintype Y] [LinearOrder Y]

def slotTable (τ : ∀ i, K i) (y : Finset Y) :=
  actualTableRead (fun _ => (Finset.univ : Finset Y).toList)
    (pickOpen a τ) (pickPair c τ) (List.finRange n) y

theorem slot_exact [∀ i, Nonempty (K i)] {A : Fin n → Y → ℂ} {C : Fin n → Fin n → ℂ}
    (ha : ∀ i y, HasSum (a i y) (A i y))
    (hc : ∀ i j, HasSum (fun p : K i × K j => c i j p.1 p.2) (C i j))
    (y : Finset Y) (hs : Summable (fun τ => slotTable a c τ y)) :
    HasSum (fun τ => slotTable a c τ y)
      (actualTableRead (fun _ => (Finset.univ : Finset Y).toList)
        A C (List.finRange n) y) := by
  classical
  let R := fun u : ∀ i, Finset (K i) => fun i l => ∑ p ∈ u i, a i l p
  let T := fun u : ∀ i, Finset (K i) => fun i j => ∑ p ∈ u i ×ˢ u j, c i j p.1 p.2
  have hA : Tendsto R atTop (𝓝 A) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have w : Tendsto (fun v : Finset (K i) => ∑ p ∈ v, a i j p) atTop (𝓝 (A i j)) := ha i j
    exact w.comp (label_limit i)
  have hC : Tendsto T atTop (𝓝 C) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have w : Tendsto (fun v : Finset (K i × K j) => ∑ p ∈ v, c i j p.1 p.2)
        atTop (𝓝 (C i j)) := hc i j
    exact w.comp (two_limit i j)
  have hw : Tendsto (fun u : Finset (∀ i, K i) => ∑ τ ∈ u, slotTable a c τ y)
      atTop (𝓝 (∑' τ, slotTable a c τ y)) := hs.hasSum
  refine (show (∑' τ, slotTable a c τ y) =
    actualTableRead (fun _ => (Finset.univ : Finset Y).toList) A C (List.finRange n) y
      from ?_) ▸ hs.hasSum
  refine tendsto_nhds_unique (hw.comp all_limit) ((table_tendsto R T hA hC y).congr' ?_)
  filter_upwards [eventually_ge_atTop (fun i => ({Classical.arbitrary (K i)} : Finset (K i)))]
    with u hu
  exact (box_table a c _ u (fun i => ⟨_,hu i (Finset.mem_singleton_self _)⟩) y).symm

end
end XuGap.RetainedPaths
#print axioms XuGap.RetainedPaths.slotTable
#print axioms XuGap.RetainedPaths.slot_exact
