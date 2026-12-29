import StressClaim

/-!
# A single Ward witness at each scale, with no assumption on the other cutoffs
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace LocalStress
variable {T : Theory}

/-- A single compact witness in each time slab suffices. A product with
a single fixed spatial cutoff rescaled to r is one possible witness. -/
def OneWard (T : Theory) : Prop :=
  ∀ (ρ τ r : ℝ), 0 < ρ → 0 < τ → 2 * ρ + τ < r →
    ∀ (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
    tsupport η ⊆ Set.Icc (-τ) τ → (∫ t, η t) = 1 →
    ∃ g : Test, HasCompactSupport g ∧ (∀ x, τ < |x 0| → g x = 0) ∧
      (∀ x, spaceSq x ≤ r ^ 2 → g x = (η (x 0) : ℂ)) ∧
      ∀ V (h : Test), HasCompactSupport h → InDiamond ρ h → ∀ α,
        T.field (T.J 0 α) g * T.field V h - T.field (T.par V) h * T.field (T.J 0 α) g =
          T.field (T.δ α V) h ∧
        T.field (T.Jb 0 α) g * T.field V h - T.field (T.par V) h * T.field (T.Jb 0 α) g =
          T.field (T.δb α V) h

def PlateauClaim : Prop := ∀ {T : Theory}, Seed T → OneWard T → Translates T

#print axioms LocalStress.OneWard
#print axioms LocalStress.PlateauClaim
end LocalStress
