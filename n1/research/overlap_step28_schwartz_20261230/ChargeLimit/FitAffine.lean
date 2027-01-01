import ChargeLimit.FitObserved
import ChargeLimit.FitSlope
import ChargeLimit.FitBracket

/-! The log of the raw density ratio lies in a fixed affine error bound on the entire half-line of bare parameters. -/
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

lemma FiniteReadings.live (h : FiniteReadings c C δ B K) (n₀ : 4 ≤ N.val)
    (ht : |t| * (N.val:ℝ)^2 ≤ δ) (e : i ≠ j) (hb : C * Real.log N.val ≤ β) :
    Live β c i j N 0 ∧ Live β c i j N t := by
  have hd := (show 0 ≤ |t| * (N.val:ℝ)^2 by positivity).trans ht
  exact ⟨((h n₀ hb (t:=0) (by simpa using hd)).2 i j e).1,((h n₀ hb ht).2 i j e).1⟩

theorem FiniteReadings.affine (h : FiniteReadings c C δ B K) (hc : IsCutoff c)
    (hB : 0 < B) (hK : 0 < K) (n₀ : 4 ≤ N.val)
    (ht : |t| * (N.val:ℝ)^2 ≤ δ) (hz : t ≠ 0) (e : i ≠ j)
    (hm : 1/2 ≤ classicalRatio i j N t) (p : Channel) :
    AffineBound (p.observed c i j N t) (C * Real.log N.val) (classicalRatio i j N t)
      (p.slope * Real.log N.val)
      (B + (B + AxialSchur.slope) * AxialSchur.errorScale +
       K * (1 + AxialSchur.errorScale) * (|t| * (N.val:ℝ)^3)^2) := by
  have hs := AxialSchur.slope_pos
  have hp := AxialSchur.scale_pos
  refine ⟨hm,by positivity,p.continuous_observed hc (fun _ hx => h.live n₀ ht e hx),?_⟩
  intro β hb
  obtain ⟨h₀,hv⟩ := h.live n₀ ht e hb
  rw [← sub_sub,classicalRatio,p.adjust h₀ hv (zero_lt_one.trans_le (h n₀ hb ht).1) hz n₀ e]
  exact (p.convert n₀ e (p.measurement h n₀ hb ht e)).trans_eq (by ring)

end ChargeLimit.BoxLaw
