import TargetThinPolynomials.AllSlots

/-! Whole-word comparison on the original array at a fixed period. The geometric and polynomial choices precede the separated-test condition and the centered estimate. -/

namespace TargetThinPolynomials
noncomputable section
open Paper Matrix MeasureTheory TargetReconstruction TargetGenerationWords TargetThinVolume
open scoped Matrix.Norms.L2Operator ComplexOrder SchwartzMap
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m n : ℕ} {c : SU2 → ℝ} {β : ℝ}

open TargetThinGluino
open TargetThinNull TargetThinAnnihilator
variable {F : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}
open Filter Topology
variable {z : ℕ → ℝ}
variable {β' : ℕ → ℕ → ℝ}

def centerAt (c : SU2 → ℝ) (K : ℕ → ℕ → ℕ+) (β' : ℕ → ℕ → ℝ)
    (m q : ℕ) : Prop :=
  ∃ B : ℕ → ℝ, slow (fun n => (K m n : ℝ)) B ∧
    ∀ᶠ n in atTop, 0 ≤ B n ∧
      ∀ P : List (Component (K m n)), P.length ≤ q →
      centeredPrice (β' m n) c P ≤ B n * ‖vacuum (K m n) (β' m n) c‖

theorem contact (hc : IsCutoff c) (hd : 0 < p m)
    (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    (aX : IsBare X F ι) (h : localSpan F)
    (hZ : ∀ l k, slow (fun n => (K m n : ℝ)) (fun n => Z m n l k))
    (hf : observed (fun n => (K m n : ℝ)) m F) (w : Word X.R) :
    ∃ t₀ q : ℕ, ∀ t ≥ t₀, centerAt c K β' m (q + populationCap t w) →
      ∀ δ : ℝ, 0 < δ → Apart (p m) δ w →
      ∀ θ : ℝ, θ < rate * (δ / (2 * p m)) →
        ∀ᶠ n in atTop, ‖projected X c β' m n t w - X.value c β' m n w‖ ≤
          Real.exp (-θ * K m n) := by
  obtain ⟨t₀,h₀⟩ := word_reach aX h w
  choose d b hb hp using label_rate hk aX h hZ hf
  refine ⟨t₀,wordDegree d w,?_⟩
  rintro t ht ⟨B,hB,hv⟩ δ hδ hsep θ hθ
  exact all_slots (d := d) hc hd hk hδ hsep hθ
    (fun e he m' n x i hi => h₀ e he m' n x i (lt_of_le_of_lt ht hi)) hb hp hB hv

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.centerAt
#print axioms TargetThinPolynomials.contact
