import RealClaim

/-!
# All energy powers and a single faithful smooth state
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.Realization

def bin (j : ℕ) : Set ℝ := {u | (j = 0 ∨ (j:ℝ) < u) ∧ u ≤ (j:ℝ)+1}

def Moments (ν : Measure ℝ) : Prop :=
  ∀ p : ℕ, ∃ C : ℝ, ∀ n : ℕ,
    ∑ j ∈ Finset.range n, ((1+(j:ℝ))^p)^2 * (ν (bin j)).toReal ≤ C

def Smooth : Prop :=
  ∀ {T : Theory}, SYM T → ∀ (x : T.H) (ν : Measure ℝ),
    Energy.Law T x ν → (x ∈ T.U.smooth ↔ Moments ν)

def SmoothLaw : Prop :=
  ∀ {T : Theory}, SYM T → ∀ e : ℝ, 0 < e →
    (∀ d : ℝ, 0 < d → (T.U.SpectrumIn (gapped d) ↔ d ≤ e)) →
    ∀ ν : Measure ℝ, (∃ x : T.U.smooth, Energy.Law T x ν) ↔
      IsFiniteMeasure ν ∧ Moments ν ∧ ∀ s : Set ℝ, MeasurableSet s →
        0 ∉ s → volume (s ∩ Ioi e) = 0 → ν s = 0

def Faithful : Prop :=
  ∀ {T : Theory}, SYM T → ∀ e : ℝ, 0 < e →
    (∀ d : ℝ, 0 < d → (T.U.SpectrumIn (gapped d) ↔ d ≤ e)) →
    ∃ x : T.U.smooth, ∃ ν, Energy.Law T x ν ∧ ∀ s : Set ℝ, MeasurableSet s →
      (ν s = 0 ↔ 0 ∉ s ∧ volume (s ∩ Ioi e) = 0)

#print axioms GoT.Realization.bin
#print axioms GoT.Realization.Moments
#print axioms GoT.Realization.Smooth
#print axioms GoT.Realization.SmoothLaw
#print axioms GoT.Realization.Faithful
end GoT.Realization
