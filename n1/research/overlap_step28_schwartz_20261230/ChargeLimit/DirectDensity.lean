import ChargeLimit.DirectChannel

/-! One logarithm of the ratio of physical densities, with all positivity conditions checked. -/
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
namespace Channel
variable (p : Channel)

def ratio (β : ℝ) (c : SU2 → ℝ) (i j : Fin 4) (N : ℕ+) (t : ℝ) :=
  p.density β c (Tree.lift (mode i j false N) t) *
    p.density β c (Tree.lift (mode i j true N) t) / p.density β c (1:GaugeField N)^2

theorem formula (h₀ : Live β c i j N 0) (h : Live β c i j N t) (hb : 0 < β) (ht : t ≠ 0) :
    0 < p.ratio β c i j N t ∧
    p.secant β c i j N t = -Real.log (p.ratio β c i j N t) / (β*t^2) := by
  have hX := p.live h false
  have hY := p.live h true
  have hp := p.cold h₀
  refine ⟨div_pos (mul_pos hX hY) (sq_pos_of_pos hp),?_⟩
  simp only [secant,if_neg ht,rate_eq,ratio,Real.log_div (mul_pos hX hY).ne'
    (sq_pos_of_pos hp).ne',Real.log_mul hX.ne' hY.ne',Real.log_pow,Nat.cast_ofNat]
  field_simp
  ring

lemma measurement (h : FiniteReadings c C δ B K) (n₀ : 4 ≤ N.val)
    (hb : C * Real.log N.val ≤ β) (ht : |t| * (N.val:ℝ)^2 ≤ δ) (e : i ≠ j) :
    |p.measured β c i j N t - p.slope * Real.log N.val| ≤
      B + K * (|t| * (N.val:ℝ)^3)^2 := by
  obtain ⟨_,hg,hs⟩ := (h n₀ hb ht).2 i j e
  cases p
  · simpa only [measured,slope,zero_mul,sub_zero] using hg
  exact hs

end Channel

end ChargeLimit.BoxLaw
