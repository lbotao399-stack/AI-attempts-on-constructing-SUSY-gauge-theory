import ChargeLimit.JetLinearZero

/-! A common modulus for the quadratic secants on the full temperature tail. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.ThermalJet

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open LocalHaar (Space put get)
open Chart (diag hessian)
variable {x : Links E} {u : Space E} {A q : Links E → ℝ} {a t M : ℝ}

open scoped ContDiff
open Chart (line first second hessian)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : ℝ × X → ℝ} {p : ℝ × X} {n : ℕ}

open LocalHaar (Env entry)
open Asymptotic (size dim)
variable {F Q : ℝ × Links E → ℝ}

variable {Z : ℝ → ℝ → ℝ} {z L g : ℝ → ℝ} {b v : ℝ}

lemma modulus (hr : 0 < r) (he : ∀ t : ℝ, |t| < r →
    |z t - z 0 - t*a - t^2*b| ≤ M * |t|^3)
    (hl : Tendsto (quotient z) (𝓝[≠] 0) (𝓝 v)) :
    ∀ t : ℝ, t ≠ 0 → |t| < r → |quotient z t - v| ≤ M * |t| := by
  rw [linear_zero hr he hl] at he
  have hb (t) (ht : t ≠ 0) (hh : |t| < r) : |quotient z t - b| ≤ M * |t| := by
    apply le_of_mul_le_mul_left _ (abs_pos.mpr (pow_ne_zero 2 ht))
    rw [← abs_mul,quotient,mul_sub,mul_div_cancel₀ _ (pow_ne_zero 2 ht),abs_pow]
    have hu := he t hh
    rw [mul_zero,sub_zero] at hu
    exact hu.trans_eq (by ring)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hh := ht.abs.const_mul M
  rw [abs_zero,mul_zero] at hh
  have h := le_of_tendsto_of_tendsto (hl.sub_const b).abs hh
    ((small hr).mono fun t h => hb t h.1 h.2)
  rwa [sub_eq_zero.mp (abs_nonpos_iff.mp h)]

theorem Expansion.modulus (h : Expansion Z)
    (hl : ∀ᶠ β : ℝ in atTop, Tendsto (quotient (Z β)) (𝓝[≠] 0) (𝓝 (L β))) :
    ∃ M r : ℝ, 0 < M ∧ 0 < r ∧ ∀ᶠ β : ℝ in atTop,
      ∀ t : ℝ, t ≠ 0 → |t| < r → |quotient (Z β) t - L β| ≤ M * |t| := by
  obtain ⟨M,r,hm,hr,he⟩ := h
  refine ⟨M,r,hm,hr,?_⟩
  filter_upwards [he,hl] with β hh hv
  obtain ⟨a,b,hb⟩ := hh
  exact ThermalJet.modulus hr hb hv

end ChargeLimit.ThermalJet
