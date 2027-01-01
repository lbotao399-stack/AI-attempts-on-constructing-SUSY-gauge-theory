import ChargeLimit.SignedCubic

/-! A direct finite-parameter error estimate for the signed integrated curvature. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Saddle

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open LocalHaar (Space put get)
open Chart (diag hessian)
variable {x : Links E} {u : Space E} {A q : Links E → ℝ} {a t M : ℝ}

open Asymptotic (Phase form cost increment gaussianMass dim normal)
variable {v : Space E} {δ ρ K B L : ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control classical data)
open Forest (linkSq)
open Fluctuation (energy amplitude center)
variable {V : GaugeField N} {D : Bounds c} (T : Control D)

open Gibbs (m peak m_pos cold)
open Fluctuation (scaled)

open Fluctuation (gaugeLoop signedLoop pf)
open Asymptotic (Window)

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ+} {B w : ι → ℝ}
  {U : (i : ι) → GaugeField (n i)}

open Fluctuation (gaugeForm response)
open Chart.Coordinates (total_small total_smul total_nonneg)
variable {τ : ι → ℝ} {X : (i : ι) → Tree.Links (n i)}

open Fluctuation (rateShift signedRateShift signedForm loopSecant signedSecant)
open Thermal.Vacuum (curvature)

lemma divided {A : Tree.Links N} (ht : t ≠ 0)
    (he : |signedDeviation β c (Tree.lift A t)| ≤ K * errorScale N β) :
    |signedRateShift β c (Tree.lift A) t - signedSecant c (Tree.lift A) t| ≤
      K * errorScale N β / t^2 := by
  rw [signedRateShift,signedSecant,← sub_div,abs_div,abs_of_pos (sq_pos_of_ne_zero ht)]
  exact div_le_div_of_nonneg_right he (sq_nonneg _)

theorem full_rate (hc : IsCutoff c) :
    ∃ δ r K C : ℝ, 0 < δ ∧ 0 < r ∧ 0 < K ∧ 0 < C ∧
    ∀ᶠ β : ℝ in atTop, ∀ {N : ℕ+} (A : Tree.Links N) (t : ℝ), t ≠ 0 →
      t^2 * Forest.mass A < δ → width N β ≤ r →
      0 < pf (Tree.lift A t) ∧ 0 < Thermal.Signed.density β c (Tree.lift A t) ∧
      |signedRateShift β c (Tree.lift A) t - signedForm c N A A / 2| ≤
        K * errorScale N β / t^2 + C * (|t| * ComplexLink.length A) * Forest.mass A := by
  obtain ⟨ρ,r,K,hρ,hr,hK,h⟩ := full_estimate hc
  obtain ⟨δ,C,hδ,hC,g⟩ := signed_ray hc
  obtain ⟨ε,hε,ha⟩ := total_small hρ zero_lt_one
  refine ⟨min ε δ,r,K,C,lt_min hε hδ,hr,hK,hC,?_⟩
  filter_upwards [h] with β hβ
  intro N A t ht hA hw
  obtain ⟨hx,hy⟩ := lt_min_iff.mp hA
  rw [← total_smul] at hx
  have hv := (ha _ hx).2.2
  rw [Gibbs.ray] at hv
  obtain ⟨_,hp,_,_,hd,_,_,he⟩ := hβ _ hv hw
  exact ⟨hp,hd,(abs_sub_le _ (signedSecant c (Tree.lift A) t) _).trans
    (add_le_add (divided ht he) (g A _ ht hy))⟩

end ChargeLimit.Saddle
