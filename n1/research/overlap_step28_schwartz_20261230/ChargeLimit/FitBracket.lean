import ChargeLimit.DirectLog

/-! A finite closed bracket for every solution, with a least solution chosen without a monotonicity assumption. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator
namespace ChargeLimit.BoxLaw

open Chart (hessian)
open LocalResponse (Coarse steps cross spike lift)
open Fluctuation (gradient SiteColour perturb grad_tangent rateShift)
open Screening (probe shape mesh mesh_pos cosSite sinSite wilsonCost)
open GaugeWave (strand sep corr)
variable {N : ℕ+} {β C B W t : ℝ} {c : SU2 → ℝ} {i j : Fin 4}
  {P : ℝ → GaugeField N} {A : Tree.Links N} {x y cut : Lattice N}
open HardStep (measuredGauge measuredSigned paired mode schurCost coefficient)
variable {α : Type} {l : Filter α} {n : α → ℕ+} {b τ : α → ℝ}
open Saddle.Matching (wilsonAt signedAt)
variable {r δ K D U V R a κ : ℝ}
variable {M E F : ℝ} {s : Bool}
variable {p : Channel}
variable {a₀ m d q z x : ℝ} {f : ℝ → ℝ}

structure AffineBound (f : ℝ → ℝ) (a m z d : ℝ) : Prop where
  slope : 1/2 ≤ m
  size : 0 ≤ d
  continuous : ContinuousOn f (Ici a)
  estimate : ∀ x, a ≤ x → |f x - (x*m + z)| ≤ d

lemma AffineBound.pos (h : AffineBound f a m z d) : 0 < m := by linarith only [h.slope]

lemma AffineBound.bracket (h : AffineBound f a m z d) (hx : a ≤ x) (he : f x = q) :
    x ∈ Icc ((q-z-d)/m) ((q-z+d)/m) := by
  obtain ⟨hl,hr⟩ := abs_le.mp (h.estimate x hx)
  rw [mem_Icc,div_le_iff₀ h.pos,le_div_iff₀ h.pos]
  constructor <;> linarith only [hl,hr,he]

theorem AffineBound.reach (h : AffineBound f a m z d) (hq : a*m + z + d ≤ q) :
    ∃ x, a ≤ x ∧ f x = q := by
  let u := (q-z-d)/m
  let v := (q-z+d)/m
  have hu : a ≤ u := (le_div_iff₀ h.pos).mpr (by linarith only [hq])
  have huv : u ≤ v := div_le_div_of_nonneg_right (by linarith only [h.size]) h.pos.le
  have hv := hu.trans huv
  have hc := h.continuous.mono (show Icc u v ⊆ Ici a from fun _ hx => hu.trans hx.1)
  have h₁ : u*m = q-z-d := div_mul_cancel₀ _ h.pos.ne'
  have h₂ : v*m = q-z+d := div_mul_cancel₀ _ h.pos.ne'
  have hp : q ∈ Icc (f u) (f v) := by
    constructor
    · linarith only [(abs_le.mp (h.estimate u hu)).2,h₁]
    linarith only [(abs_le.mp (h.estimate v hv)).1,h₂]
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc huv hc hp
  exact ⟨x,hu.trans hx.1,he⟩

end ChargeLimit.BoxLaw
