import ChargeLimit.DirectLog

/-! Continuity of both Haar marginals in the inverse coupling with the cutoff held fixed. -/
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

lemma temperature_continuous (hc : IsCutoff c) (V : GaugeField N) :
    Continuous (fun β => TreeHaar.density β c V) := by
  have hi : Continuous (Function.uncurry (fun β : ℝ => Laplace.integrand β c V)) :=
    ((Laplace.pre_cont hc V).comp continuous_snd).mul
      (continuous_fst.neg.mul ((Laplace.action_cont V).comp continuous_snd)).rexp
  have ht : Continuous (fun β => Laplace.partition β c V) := by
    simpa only [MeasureTheory.setIntegral_univ] using!
      continuous_parametric_integral_of_continuous (μ:=Haar.law (TreeHaar.Free N)) hi isCompact_univ
  simp_rw [Laplace.exact_density _ hc]
  exact (continuous_id.mul continuous_const).rexp.mul ht

lemma Channel.continuous (p : Channel) (hc : IsCutoff c) (V : GaugeField N) :
    Continuous (fun β => p.density β c V) := by
  cases p
  · exact temperature_continuous hc V
  exact (temperature_continuous hc V).mul continuous_const

def Channel.observed (p : Channel) (c : SU2 → ℝ) (i j : Fin 4) (N : ℕ+) (t β : ℝ) :=
  -Real.log (p.ratio β c i j N t) / t^2 / schurCost i j N

lemma Channel.observe (p : Channel) (h₀ : Live β c i j N 0) (ht : Live β c i j N t)
    (hp : 0 < β) (hz : t ≠ 0) :
    p.observed c i j N t β = β * (p.secant β c i j N t / schurCost i j N) := by
  rw [observed,(p.formula h₀ ht hp hz).2,← mul_div_assoc,← div_div,← mul_div_assoc,mul_div_cancel₀ _ hp.ne']

end ChargeLimit.BoxLaw
