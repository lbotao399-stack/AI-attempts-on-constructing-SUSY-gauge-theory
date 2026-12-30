import RealExact

/-!
# Diagonal Euclidean time readout at the sharp edge
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.SlowEdge
variable {T : Theory}

def read (ν : Measure ℝ) (e t : ℝ) : ℝ := ∫ u, Real.exp (-(t * (u-e))) ∂ν

def Fading : Prop :=
  ∀ {T : Theory}, SYM T → ∀ e : ℝ, 0 < e →
    (∀ d : ℝ, 0 < d → (T.U.SpectrumIn (gapped d) ↔ d ≤ e)) →
    ∀ (v : T.H) (ν : Measure ℝ), Energy.Law T v ν → ⟪(T.Ω : T.H), v⟫_ℂ = 0 →
    Tendsto (read ν e) atTop (𝓝 0)

def Obstruction : Prop :=
  ∀ {T : Theory}, SYM T → ∀ e : ℝ, 0 < e →
    (∀ d : ℝ, 0 < d → (T.U.SpectrumIn (gapped d) ↔ d ≤ e)) →
    ∀ h : ℝ, 0 < h → ∀ r : ℕ → ℝ → ℝ, (∀ k, Tendsto (r k) atTop (𝓝 0)) →
    ∃ v : T.U.smooth, ∃ ν : Measure ℝ, Energy.Law T v ν ∧
      ‖(v : T.H)‖ = 1 ∧ ⟪(T.Ω : T.H), (v : T.H)⟫_ℂ = 0 ∧
      (∀ s : Set ℝ, MeasurableSet s → (ν s = 0 ↔ volume (s ∩ Ioc e (e+h)) = 0)) ∧
      Tendsto (read ν e) atTop (𝓝 0) ∧
      ∀ k : ℕ, ∀ c : ℝ, ∀ᶠ t in atTop, c * |r k t| < read ν e t

def Exact : Prop := Realization.Exact ∧ Fading ∧ Obstruction

#print axioms GoT.SlowEdge.read
#print axioms GoT.SlowEdge.Fading
#print axioms GoT.SlowEdge.Obstruction
#print axioms GoT.SlowEdge.Exact
end GoT.SlowEdge
