import ChargeLimit.FitAffine
import ChargeLimit.FitLeast

/-! Uniform constants for the continuous physical reading and its controlled inverse on all small nonzero transverse waves. -/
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

def readoutError (B K : ℝ) (N : ℕ+) (t : ℝ) := B + K * (|t| * (N.val:ℝ)^3)^2

structure Calibration (c : SU2 → ℝ) (C δ B K M : ℝ) : Prop where
  ready : ∀ {N : ℕ+} {t : ℝ}, 4 ≤ N.val → |t| * (N.val:ℝ)^2 ≤ δ → t ≠ 0 →
    ∀ i j, i ≠ j →
      |classicalRatio i j N t - 1| ≤ M * (|t| * N.val)^2 ∧
      (∀ β, C * Real.log N.val ≤ β → 1 ≤ β ∧ Live β c i j N 0 ∧ Live β c i j N t) ∧
      ∀ p : Channel,
        AffineBound (p.observed c i j N t) (C * Real.log N.val) (classicalRatio i j N t)
          (p.slope * Real.log N.val) (readoutError B K N t)

theorem Setup.calibration (T : Setup c) :
    ∃ C δ B K M : ℝ, 0 < C ∧ 0 < δ ∧ 0 < B ∧ 0 < K ∧ 0 < M ∧ Calibration c C δ B K M := by
  obtain ⟨C,δ,B,K,hC,hd,hB,hK,h⟩ := T.finite_readings
  obtain ⟨a,M,ha,hM,hm⟩ := fixed_multiplier T.L
  have hs := AxialSchur.slope_pos
  have hp := AxialSchur.scale_pos
  refine ⟨C,min δ a,B + (B + AxialSchur.slope) * AxialSchur.errorScale,
    K * (1 + AxialSchur.errorScale),M,hC,lt_min hd ha,by positivity,by positivity,hM,⟨?_⟩⟩
  intro N t n₀ ht hz i j e
  obtain ⟨hu,hv⟩ := le_min_iff.mp ht
  obtain ⟨he,hf⟩ := hm n₀ hv i j e
  exact ⟨hf,fun β hb => ⟨(h n₀ hb hu).1,h.live n₀ hu e hb⟩,
    h.affine T.profile.valid hB hK n₀ hu hz e he⟩

theorem calibration : ∃ c : SU2 → ℝ, IsCutoff c ∧
    ∃ C δ B K M : ℝ, 0 < C ∧ 0 < δ ∧ 0 < B ∧ 0 < K ∧ 0 < M ∧ Calibration c C δ B K M := by
  obtain ⟨c,hc,⟨T⟩⟩ := setup
  exact ⟨c,hc,T.calibration⟩

end ChargeLimit.BoxLaw
