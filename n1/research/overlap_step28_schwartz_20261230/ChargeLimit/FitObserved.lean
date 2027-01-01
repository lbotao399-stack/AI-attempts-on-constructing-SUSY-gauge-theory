import ChargeLimit.FitTemperature

/-! On a positive band the raw log-density reading is a continuous function of the actual bare parameter. -/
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

lemma Channel.continuous_observed (p : Channel) (hc : IsCutoff c)
    {S : Set ℝ} (hh : ∀ β ∈ S, Live β c i j N 0 ∧ Live β c i j N t) :
    ContinuousOn (p.observed c i j N t) S := by
  let X := Tree.lift (mode i j false N) t
  let Y := Tree.lift (mode i j true N) t
  have hd : ContinuousOn (fun β => p.ratio β c i j N t) S :=
    ((p.continuous hc X).mul (p.continuous hc Y)).continuousOn.div
      ((p.continuous hc (1:GaugeField N)).pow 2).continuousOn
      (fun β h => (sq_pos_of_pos (p.cold (hh β h).1)).ne')
  have he (β : ℝ) (h : β ∈ S) : p.ratio β c i j N t ≠ 0 := by
    obtain ⟨h₀,ht⟩ := hh β h
    exact (div_pos (mul_pos (p.live ht false) (p.live ht true)) (sq_pos_of_pos (p.cold h₀))).ne'
  exact (((hd.log he).neg.div_const _).div_const _)

lemma Channel.adjust (p : Channel) (h₀ : Live β c i j N 0) (ht : Live β c i j N t)
    (hp : 0 < β) (hz : t ≠ 0) (n₀ : 4 ≤ N.val) (e : i ≠ j) :
    p.observed c i j N t β - β * (classicalPair i j N t / schurCost i j N) =
       p.measured β c i j N t * (wilsonCost N / schurCost i j N) := by
  rw [p.observe h₀ ht hp hz]
  have he := p.uncenter β c i j N t
  have hw := (Screening.cost_pos (N:=N) (by omega)).ne'
  have hs := (AxialSchur.strict (N:=N) (by omega) e).1.ne'
  rw [← sub_eq_iff_eq_add] at he
  rw [← he]
  field_simp
  ring

end ChargeLimit.BoxLaw
