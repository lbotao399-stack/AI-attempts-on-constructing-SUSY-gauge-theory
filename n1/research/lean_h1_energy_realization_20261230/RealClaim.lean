import EnergyClaim

/-!
# Which finite energy laws are realized by a single vector?
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.Realization

def Attainable : Prop :=
  ∀ {T : Theory}, SYM T → ∀ e : ℝ, 0 < e →
    (∀ d : ℝ, 0 < d → (T.U.SpectrumIn (gapped d) ↔ d ≤ e)) →
    ∀ ν : Measure ℝ, (∃ x : T.H, Energy.Law T x ν) ↔
      IsFiniteMeasure ν ∧ ∀ s : Set ℝ, MeasurableSet s →
        0 ∉ s → volume (s ∩ Ioi e) = 0 → ν s = 0

#print axioms GoT.Realization.Attainable
end GoT.Realization
