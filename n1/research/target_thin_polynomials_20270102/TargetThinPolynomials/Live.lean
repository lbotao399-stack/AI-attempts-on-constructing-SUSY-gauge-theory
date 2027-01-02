import TargetThinPolynomials.Picks

/-! Uniform price of each live configuration. Only the original labels are tested for locality and cost. Their turned copies satisfy both estimates automatically. -/

namespace TargetThinPolynomials
noncomputable section
open Paper Matrix MeasureTheory TargetReconstruction TargetGenerationWords TargetThinVolume
open scoped Matrix.Norms.L2Operator ComplexOrder SchwartzMap
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m n : ℕ} {c : SU2 → ℝ} {β : ℝ}

open TargetThinGluino
open TargetThinNull TargetThinAnnihilator
variable {l : List (Sample X m n)} {w : Word X.R} {δ : ℝ} {t r : ℕ}
variable {d : X.R → ℕ} {b : X.R → ℝ} {B : ℝ}
def price (r q M : ℕ) (A B : ℝ) : ℝ :=
  602 * (A * (2^(q/2)*B)) * (M:ℝ)^2 * Real.exp (-rate * r)

theorem sample_price (hc : IsCutoff c)
    (hd : 0 < p m) (hs : Apart (p m) δ w)
    (hr : 0 < r) (hk : 2 * (p m / K m n) * ((t + t + r : ℕ) : ℝ) ≤ δ)
    (ha : ∀ e ∈ w, reaches X t e.1)
    (hp : ∀ e ∈ w, ∀ x, costs (d e.1) (b e.1) (X.Φ m n e.1 x))
    (hB : 0 ≤ B)
    (hv : ∀ P : List (Component (K m n)), P.length ≤ wordDegree d w + populationCap t w →
      centeredPrice β c P ≤ B * ‖vacuum (K m n) β c‖)
    (small : (populationCap t w:ℝ)^2 * penalty r ≤ 1)
    (hl : liveList (weight X m n) w l) :
    ‖expectation β c (l.map (pieceAt X m n t)).prod -
      expectation β c (l.map (atom X m n)).prod‖ ≤
      price r (wordDegree d w) (populationCap t w) (wordCost b w) B := by
  have h₁ : ∀ i ∈ l, reaches X t (label i) :=
    fun i hi => arm_reach _ (ha _ (sample_sub hl hi))
  have h₂ : ∀ i ∈ l, costs (d i.1.1) (b i.1.1) (X.Φ m n (label i) (place i)) :=
    fun i hi => arm_cost _ (hp _ (sample_sub hl hi) _)
  have h₃ := site_price (v := label) (d := fun i => d i.1.1) (b := fun i => b i.1.1)
    (β := β) hc hr (sample_clear hl hd hs hk) h₁ h₂ hB (sample_cap hl t)
    (by rw [pass_list d hl]; exact hv) small
  rw [pick_reduced, pick_original, pass_list d hl, pass_list b hl] at h₃
  exact h₃

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.price
#print axioms TargetThinPolynomials.sample_price
