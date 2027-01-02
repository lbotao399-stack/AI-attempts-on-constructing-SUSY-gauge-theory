import TargetThinPolynomials.Exponent

/-! A single exponential estimate for every slot of an original smeared word. The integer margin is used only in the proof. -/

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
variable {w : Word X.R} {d : X.R → ℕ} {b : X.R → ℕ → ℝ}
  {B : ℕ → ℝ} {β' : ℕ → ℕ → ℝ} {t : ℕ}

theorem all_slots (hc : IsCutoff c) (hd : 0 < p m)
    (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    {δ θ : ℝ} (hδ : 0 < δ) (hs : Apart (p m) δ w)
    (hθ : θ < rate * (δ / (2 * p m)))
    (ha : ∀ e ∈ w, reaches X t e.1)
    (hb : ∀ v, slow (fun n => (K m n : ℝ)) (b v))
    (hp : ∀ v n x, costs (d v) (b v n) (X.Φ m n v x))
    (hB : slow (fun n => (K m n : ℝ)) B)
    (hv : ∀ᶠ n in atTop, 0 ≤ B n ∧
      ∀ P : List (Component (K m n)), P.length ≤ wordDegree d w + populationCap t w →
      centeredPrice (β' m n) c P ≤ B n * ‖vacuum (K m n) (β' m n) c‖) :
    ∀ᶠ n in atTop, ‖projected X c β' m n t w - X.value c β' m n w‖ ≤
      Real.exp (-θ * K m n) := by
  have hrate := rate_pos
  obtain ⟨ξ,hξ,hlt⟩ := exists_between (show max 0 (θ * (2 * p m) / rate) < δ by
    rw [max_lt_iff,div_lt_iff₀ hrate]
    rw [← mul_div_assoc, lt_div_iff₀ (by positivity)] at hθ
    exact ⟨hδ,by linarith⟩)
  obtain ⟨hx,hu⟩ := max_lt_iff.mp hξ
  have hθ' : θ < rate * (ξ / (2 * p m)) := by
    rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]
    rw [div_lt_iff₀ hrate] at hu
    linarith
  let r (n : ℕ) := margin (p m) ξ (K m n)
  have hr (n : ℕ) : ξ / (2 * p m) * K m n ≤ r n := margin_ge _ _ _
  have h₁ := eventually_small (show 0 < ξ / (2 * p m) by positivity)
    (populationCap t w) hk r hr
  have h₂ := price_slack (cost_rate hk hb w) hB hk (wordDegree d w)
    (populationCap t w) (testCost w) hθ' hr
  filter_upwards [hv,h₁,h₂,margin_safe hd hx hlt hk t] with n hn hi hj hl
  refine (smeared (d := d) (b := fun v => b v n) β' hc hd hs
    (margin_pos hd hx (K m n)) hl.2 ha (fun e _ x => hp e.1 n x)
    hn.1 hn.2 hi).trans ((mul_le_mul_of_nonneg_right (load_le hd hl.1 w) ?_).trans hj)
  have ha' := word_nonneg (b := fun v => b v n) (fun v => (hp v n 0).nonneg) w
  have hb' := hn.1
  unfold price
  positivity

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.all_slots
