import GapAverage.Products
import TargetReconstruction.OneInputs

/-!
# The mass gap beside the one list

`OneInputs` with the clauses of the gap, which are word for word those of `Gap` in `Products.lean` and concern the schedule `0` only. A repackaging: **no clause is new, and none is proved here.** `OneArray.Gap` contains the clause `energy` of `OneArray` once more, with the clauses of the gap for the SAME data of the limit.
-/

noncomputable section
open Complex Filter Matrix MeasureTheory Set
open TargetReconstruction
open scoped Topology ComplexConjugate

/-- **OPEN, not proved.** The clauses of the gap for every limit that the array allows, where the energy density is not positive. -/
def TargetReconstruction.OneArray.Gap {c : Paper.SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ} {e : ℕ → ℝ} (a : OneArray c p N β e) : Prop :=
  ∀ (X : RawArray p N a.Z) ι, IsBare X a.mix ι → ∀ φ ψ S W, StrictMono φ → StrictMono ψ → X.CutoffLimit c β φ S → PeriodLimit ψ S W →
    ∃ (ℓ : ℝ) (t : ℕ → ℕ), StrictMono t ∧ Tendsto (fun i => e (ψ (t i))) atTop (𝓝 ℓ) ∧
      (ℓ ≤ 0 → ∃ Y : LimitData X W, Nonempty (GapAverage.GapClauses Y.o (pointsOf Y.W') Y.j Y.d Y.δ Y.z Y.y))

namespace GapAverage

/-- **The mass gap from the one list and the clauses of the gap.** Conditional. -/
def GapFromOne : Prop := Nonempty (OneInputs fun a => a.Products ∧ a.Gap) → GapFromTarget.SuperYangMillsWithGap

/-- The selection is that of `rootFromOne`. -/
theorem gapFromOne : GapFromOne := by
  rintro ⟨I⟩
  obtain ⟨δ, hI, c, q, hc, hq, e, he, A, Q, G⟩ := I.estimates.select (fun p N β e => ∃ a : OneArray I.P.c p N β e, a.Products ∧ a.Gap) I.arrays
  have hqs := hq.tendsto_atTop
  have hct := hc.tendsto_atTop
  have period := fun m => I.P.period (q m)
  obtain ⟨X, ι, hX⟩ := A.bare
  obtain ⟨O, g⟩ := oneLattice_of_products X I.P.cutoff period (I.P.periods.comp hqs) (I.P.cells.imp fun ℓ h => ⟨h.1, hqs.eventually h.2⟩) (fun m => (I.P.sites _).comp hct)
    (fun m => (I.estimates.weak _ δ (Ioo_subset_Icc_self hI)).comp hct) A.blocks (Q.1 X ι hX) Q.2
    (A.laws X ι hX I.P.cutoff period fun m => hct.eventually (I.even _))
    fun φ ψ S W hφ hψ hS hW => by
      obtain ⟨ℓ, u, hu, hℓ, h⟩ := G X ι hX φ ψ S W hφ hψ hS hW
      exact h (tendsto_nhds_unique hℓ (he.comp (hψ.comp hu).tendsto_atTop)).le
  exact gapFromWords ⟨O.toWords targetCutoffs firstFromCutoff pointsFromWords convergesFromCutoffs, g⟩

/-- The same statement with its hypothesis written out. Conditional, as `gapFromOne` says. -/
theorem superYangMillsWithGap_of_one (h : Nonempty (OneInputs fun a => a.Products ∧ a.Gap)) : GapFromTarget.SuperYangMillsWithGap := gapFromOne h

end GapAverage
