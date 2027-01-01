import ChargeLimit.LimitWhole
import ChargeLimit.LoopVarying

/-! The physical one-loop error on small rays when the period, velocities, inverse coupling and ray parameter all vary. -/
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

lemma rays_local (hδ : 0 < δ) (ht : Tendsto τ l (𝓝 0))
    (ha : ∀ᶠ i in l, Forest.mass (X i) ≤ R) :
    ∀ᶠ i in l, linkSq chord (Tree.lift (X i) (τ i)) < δ := by
  obtain ⟨ε,he,h⟩ := total_small hδ (show (0:ℝ) < 1 by norm_num)
  have hh := (ht.pow 2).mul_const R
  rw [zero_pow (by decide),zero_mul] at hh
  filter_upwards [ha,hh.eventually (gt_mem_nhds he)] with i hx hi
  have hm : Forest.mass (τ i • X i) < ε := by
    rw [total_smul]
    exact (mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans_lt hi
  rw [← Gibbs.ray]
  exact (h _ hm).2.2

theorem ray_law (hc : IsCutoff c) (hb : Tendsto B l atTop) (ht : Tendsto τ l (𝓝 0))
    (hn : ∀ᶠ i in l, τ i ≠ 0) (ha : ∀ᶠ i in l, Forest.mass (X i) ≤ R)
    (he : Tendsto (fun i => errorScale (n i) (B i) / (τ i)^2) l (𝓝 0)) :
    Converges c l (fun i => Tree.lift (X i) (τ i)) B (fun i => (τ i)^2) := by
  obtain ⟨δ,hd,h⟩ := limits hc
  have hh := ht.pow 2
  rw [zero_pow (by decide)] at hh
  have hw : ∀ᶠ i in l, 0 < (τ i)^2 ∧ (τ i)^2 ≤ 1 :=
    (hn.and (hh.eventually (ge_mem_nhds zero_lt_one))).mono fun _ hi => ⟨sq_pos_of_ne_zero hi.1,hi.2⟩
  exact h hb (rays_local hd ht ha) (hw.mono fun _ hi => hi.1) (small_width hb hw he) he

end ChargeLimit.Saddle
