import ChargeLimit.FitTemperature

/-! The two raw physical readings differ by a quantity independent of the bare inverse coupling. -/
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
variable {u : α → ℝ} {Q : ℝ}

open Fluctuation (pf)

def matterRatio (i j : Fin 4) (N : ℕ+) (t : ℝ) :=
  pf (Tree.lift (mode i j false N) t) * pf (Tree.lift (mode i j true N) t) /
    pf (1:GaugeField N)^2

def matterShift (i j : Fin 4) (N : ℕ+) (t : ℝ) :=
  -Real.log (matterRatio i j N t) / t^2 / schurCost i j N

lemma ratio_factor (β : ℝ) (c : SU2 → ℝ) (i j : Fin 4) (N : ℕ+) (t : ℝ) :
    Channel.signed.ratio β c i j N t = Channel.gauge.ratio β c i j N t * matterRatio i j N t := by
  simp only [Channel.ratio,Channel.density,Thermal.Signed.density,matterRatio,pf,mul_pow]
  rw [div_mul_div_comm]
  ring

lemma split_reading (h₀ : Live β c i j N 0) (ht : Live β c i j N t) (hp : 0 < β)
    (hz : t ≠ 0) :
    0 < matterRatio i j N t ∧ Channel.signed.observed c i j N t β =
      Channel.gauge.observed c i j N t β + matterShift i j N t := by
  have hs := (Channel.signed.formula h₀ ht hp hz).1
  have hg := (Channel.gauge.formula h₀ ht hp hz).1
  rw [ratio_factor] at hs
  have hm := (mul_pos_iff_of_pos_left hg).mp hs
  refine ⟨hm,?_⟩
  rw [Channel.observed,Channel.observed,matterShift,ratio_factor,
    Real.log_mul hg.ne' hm.ne',neg_add,add_div,add_div]

end ChargeLimit.BoxLaw
