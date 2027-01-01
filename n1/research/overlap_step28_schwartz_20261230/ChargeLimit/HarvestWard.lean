import ChargeLimit.HarvestPath

/-! Both exact Ward identities and the zero-divergence equation for the actual finite-coupling Hessian. -/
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

namespace Setup

variable (T : Setup c)
include T

theorem gauge (hb : 0 < β) (A : Tree.Links N) (w : SiteColour N) :
    actual β c N (A+gradient w) (A+gradient w) = actual β c N A A := by
  have k := Tree.lifted A
  have he := T.variation hb (grad_tangent k w)
  have hh : rateShift β c (Fluctuation.perturb (Tree.lift A) w) = rateShift β c (Tree.lift A) := by
    funext t
    rw [rateShift,Fluctuation.perturb,Fluctuation.rate_gauge T.profile.valid,Fluctuation.minimum_gauge,rateShift]
  rw [hh] at he
  linarith only [tendsto_nhds_unique he (T.variation hb k)]

theorem gradients (hb : 0 < β) (A : Tree.Links N) (w : SiteColour N) :
    actual β c N A (gradient w) = 0 ∧ actual β c N (gradient w) A = 0 := by
  have hz := T.gauge hb 0 w
  simp only [zero_add,map_zero] at hz
  have hg := T.gauge hb A w
  have hs := T.symmetric β (gradient w) A
  simp only [map_add,add_apply,hz,hs] at hg
  rw [hs]
  constructor <;> linarith only [hg]

theorem divergence (hb : 0 < β) (A : Tree.Links N) (x : Lattice N) (a : Fin 3) :
    Fluctuation.divergence (actual β c N) A x a = 0 := by
  rw [Fluctuation.divergence_eq]
  exact (T.gradients hb A (Fluctuation.spike x a)).1

theorem longitudinal (hb : 0 < β) (n : 1 < N.val) (cut : Lattice N)
    (i : Fin 4) (s : Bool) (A : Tree.Links N) :
    actual β c N A (probe i (shape cut i s)) = 0 := by
  rw [GaugeWave.difference n]
  exact (T.gradients hb A _).1

end Setup

end ChargeLimit.BoxLaw
