import ChargeLimit.LimitRays

/-! Matching the actual integrated one-loop secant with the transverse response, at varying period and velocities. -/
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

open Fluctuation (rateShift signedRateShift loopSecant signedSecant)

theorem joint (hc : IsCutoff c) (hb : Tendsto B l atTop) (ht : Tendsto τ l (𝓝 0))
    (hn : ∀ᶠ i in l, τ i ≠ 0) (ha : ∀ᶠ i in l, Forest.mass (X i) ≤ R)
    (he : Tendsto (fun i => errorScale (n i) (B i) / (τ i)^2) l (𝓝 0)) :
    Tendsto (fun i => rateShift (B i) c (Tree.lift (X i)) (τ i) - response c (Tree.lift (X i)))
      l (𝓝 0) ∧
    ((∀ᶠ i in l, 0 < pf (Tree.lift (X i) (τ i))) →
      Tendsto (fun i => signedRateShift (B i) c (Tree.lift (X i)) (τ i) -
        (response c (Tree.lift (X i)) - Thermal.Vacuum.secant (Tree.lift (X i)) (τ i)))
        l (𝓝 0)) := by
  obtain ⟨_,hg,hs⟩ := ray_law hc hb ht hn ha he
  have hh : Tendsto (fun i => loopSecant c (Tree.lift (X i)) (τ i) -
      response c (Tree.lift (X i))) l (𝓝 0) := by
    apply (FreeHessian.varying hc ht hn ha).congr'
    filter_upwards with i
    rw [(Fluctuation.diagonal hc (X i)).1]
    rfl
  constructor
  · have h := hg.add hh
    rw [zero_add] at h
    apply h.congr'
    filter_upwards with i
    dsimp only [deviation,loopSecant,rateShift]
    rw [sub_div,sub_add_sub_cancel]
  intro hp
  have h := (hs hp).2.add hh
  rw [zero_add] at h
  apply h.congr'
  filter_upwards with i
  have eq : signedDeviation (B i) c (Tree.lift (X i) (τ i)) / (τ i)^2 =
      signedRateShift (B i) c (Tree.lift (X i)) (τ i) - signedSecant c (Tree.lift (X i)) (τ i) := by
    rw [signedDeviation,sub_div,signedRateShift,signedSecant]
  rw [eq,Fluctuation.signed_secant]
  ring

end ChargeLimit.Saddle
