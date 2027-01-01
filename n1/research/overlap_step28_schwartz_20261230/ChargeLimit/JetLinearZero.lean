import ChargeLimit.JetExpansion

/-! A finite second difference limit forces the linear Taylor coefficient to vanish. -/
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

def quotient (z : ℝ → ℝ) (t : ℝ) := (z t - z 0) / t^2

lemma small (hr : 0 < r) : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 ∧ |t| < r := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℝ) hr)]
    with t ht hh
  exact ⟨ht,by simpa [Real.dist_eq] using hh⟩

lemma linear_zero (hr : 0 < r) (he : ∀ t : ℝ, |t| < r →
    |z t - z 0 - t*a - t^2*b| ≤ M * |t|^3)
    (hl : Tendsto (quotient z) (𝓝[≠] 0) (𝓝 v)) : a = 0 := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hu := ((ht.mul (hl.sub_const b)).sub_const a).abs
  have hw := (ht.abs.pow 2).const_mul M
  simp only [zero_mul,zero_sub,abs_neg,abs_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,mul_zero] at hu hw
  apply abs_nonpos_iff.mp
  apply le_of_tendsto_of_tendsto hu hw
  filter_upwards [small hr] with t ht
  apply le_of_mul_le_mul_left _ (abs_pos.mpr ht.1)
  rw [← abs_mul,quotient,show t * (t * ((z t-z 0)/t^2-b)-a) =
    z t-z 0-t*a-t^2*b by field_simp [ht.1]; ring]
  exact (he _ ht.2).trans_eq (by ring)

end ChargeLimit.ThermalJet
