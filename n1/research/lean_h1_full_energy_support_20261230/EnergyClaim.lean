import GoT.Defs

/-!
# Energy laws of the original time translations
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace GoT.Energy

/-- A finite measure characterized solely by real time diagonal matrix elements. -/
def Law (T : Theory) (x : T.H) (μ : Measure ℝ) : Prop :=
  IsFiniteMeasure μ ∧ ∀ t : ℝ,
    ⟪x, T.U.trans (EuclideanSpace.single 0 t) x⟫_ℂ =
      ∫ a : ℝ, Complex.exp ((↑(a*t) : ℂ) * Complex.I) ∂μ

def EnergySupport : Prop :=
  ∀ T : Theory, SYM T → ∃ e : ℝ, 0 < e ∧
    (∀ d : ℝ, 0 < d → (T.U.SpectrumIn (gapped d) ↔ d ≤ e)) ∧
    (∀ x : T.H, ∃! μ : Measure ℝ, Law T x μ) ∧
    (∀ x : T.H, ∀ μ, Law T x μ →
      μ {0} = ENNReal.ofReal (‖⟪(T.Ω : T.H), x⟫_ℂ‖ ^ 2)) ∧
    (∀ s : Set ℝ, MeasurableSet s →
      ((∀ x : T.H, ∀ μ, Law T x μ → μ s = 0) ↔
        0 ∉ s ∧ volume (s ∩ Ioi e) = 0))

#print axioms GoT.Energy.Law
#print axioms GoT.Energy.EnergySupport
end GoT.Energy
