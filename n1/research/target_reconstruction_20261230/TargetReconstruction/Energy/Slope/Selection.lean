import TargetReconstruction.Energy.Slope.Facts
import TargetReconstruction.Energy.Slope.OfGood
import TargetReconstruction.Energy.Slope.Common

/-!
# The selection without a growth estimate

`selection_of_facts` is the theorem `SlopeSelection.selection` (Lean 4.19, `n1/research/overlap_energy_selection_20261231`, #2368, Guo Shaoyang, assisted by GPT-6.3 Astra) for the model of `EnergyInputs.lean`. The files of its proof are ported in this directory.
`selectionNoGrowth` joins it with `facts_of_goodNoGrowth`. Both are closed: no lattice and no field, and no estimate is proved.
-/

namespace TargetReconstruction
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

namespace Energy

/-- The same model for the ported proof, whose structures have the same fields. -/
def Model.slope (X : Model) : LatticeDag.Energy.Model := ⟨X.R, X.lo, X.hi, X.C₁, X.k, X.K, X.V, X.F, X.FP, X.b, X.q⟩

theorem Model.at_slope {X : Model} {δ : ℝ} {i : ℕ} {c : ℕ → ℕ} {H r e : ℝ} : X.slope.At δ i c H r e ↔ X.At δ i c H r e :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩

theorem Facts.slope {X : Model} (g : Facts X) : SlopeSelection.Facts X.slope where
  R := g.R
  lo := g.lo
  hi := g.hi
  C₁ := g.C₁
  space := g.space
  kpos := g.kpos
  volume_one := g.volume_one
  volume_step := g.volume_step
  size := g.size
  point := g.point
  real := g.real
  ratio := g.ratio
  twist := g.twist
  magnetic := g.magnetic
  coupling := g.coupling
  rate := g.rate
  same := g.same
  shift := g.shift
  sign K ε hε := (g.sign K ε hε).mono fun _ h δ hδ c hc H r e a => h δ hδ c hc H r e (Model.at_slope.1 a)

/-- **Closed: the hypotheses `Facts` give the conclusion of `SelectionNoGrowth`.** -/
theorem selection_of_facts {X : Model} (g : Facts X) :
    ∃ c q : ℕ → ℕ, StrictMono c ∧ StrictMono q ∧ ∃ H r e : ℕ → ℝ → ℝ, ∀ᵐ δ : ℝ ∂volume.restrict X.window,
      δ ∈ Ioo X.lo X.hi ∧ (∀ i, X.At δ i c (H i δ) (r i δ) (e i δ) ∧ r i δ ≤ 1) ∧ Tendsto (fun n => e (q n) δ) atTop (𝓝 0) ∧
        ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ B : ℝ, ∀ n, H (q (s n)) δ ≤ B := by
  obtain ⟨c, q, hc, hq, H, r, e, h⟩ := SlopeSelection.selection g.slope
  exact ⟨c, q, hc, hq, H, r, e, h.mono fun δ hδ => ⟨hδ.1, fun i => ⟨Model.at_slope.1 (hδ.2.1 i).1, (hδ.2.1 i).2⟩, hδ.2.2⟩⟩

/-- **Closed: `SelectionNoGrowth` holds.** -/
theorem selectionNoGrowth : SelectionNoGrowth := fun _ h => selection_of_facts (facts_of_goodNoGrowth h)

end Energy

end
end TargetReconstruction
