import ChargeLimit.DirectWindow

/-! An estimate for the observed finite-amplitude cost divided by the exact classical Schur coefficient. -/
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

lemma DirectWindow.physical (h : DirectWindow c C δ B K M) (n₀ : 4 ≤ N.val)
    (hb : C * Real.log N.val ≤ β) (ht : |t| * (N.val:ℝ)^2 ≤ δ) (e : i ≠ j)
    (p : Channel) (h₀ : t ≠ 0) :
    0 < p.ratio β c i j N t ∧
    p.secant β c i j N t = -Real.log (p.ratio β c i j N t) / (β*t^2) := by
  obtain ⟨hp,hg⟩ := h n₀ hb ht
  have hd := (show 0 ≤ |t| * (N.val:ℝ)^2 by positivity).trans ht
  have hz := h n₀ hb (t:=0) (by simpa using hd)
  exact p.formula (hz.2 i j e).1 (hg i j e).1 (zero_lt_one.trans_le hp) h₀

lemma DirectWindow.error (h : DirectWindow c C δ B K M) (n₀ : 4 ≤ N.val)
    (hb : C * Real.log N.val ≤ β) (ht : |t| * (N.val:ℝ)^2 ≤ δ) (e : i ≠ j)
    (p : Channel) :
    |p.secant β c i j N t / schurCost i j N - (1 + p.slope * Real.log N.val / β)| ≤
      B / β + K * ((|t| * (N.val:ℝ)^3)^2 / β) + M * (|t| * N.val)^2 := by
  obtain ⟨hp,hg⟩ := h n₀ hb ht
  have hp' := zero_lt_one.trans_le hp
  apply le_of_mul_le_mul_left _ hp'
  rw [← show |β| = β from abs_of_pos hp',← abs_mul,abs_of_pos hp']
  have he (x y : ℝ) : β * (x - (1 + y / β)) = β * (x - 1) - y := by field_simp; ring
  rw [he]
  refine ((hg i j e).2 p).trans_eq ?_
  rw [mul_add β,mul_add β,mul_div_cancel₀ B hp'.ne',mul_left_comm β K,
    mul_div_cancel₀ _ hp'.ne',mul_assoc β M]

end ChargeLimit.BoxLaw
