import ChargeLimit.TraceFormula

/-! The local cutoff contribution to the log of the moving amplitude. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Fluctuation

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

open Asymptotic (Phase gaussianMass dim)
open Chart.Coordinates (classical)
variable {L : Bounds c} (T : Control L)

open scoped ContDiff
open Chart.Coordinates (data)
open LocalHaar (Env entry)
open Thermal.Model (Fields)
open ThermalJet (Regular Moving Expansion changeLog)
variable {P : ℝ → GaugeField N} {A : Tree.Links N}

open Asymptotic.Gaussian (matrix determinant Axis basis)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Ψ : X → GaugeField N} {a : X}

def minimizer (P : ℝ → GaugeField N) (t : ℝ) := fill (P t) (center (P t))

lemma tangent_minimizer (k : Tree.Tangent P A) :
    Tree.Tangent (minimizer P) (Forest.optimum N A) := by
  have he : minimizer P = Optimum.rooted (fun t => (Optimum.minimize (P t)).choose) :=
    funext fun _ => center_eq _
  rw [he]
  exact Optimum.minimizer k (fun _ => (Optimum.minimize _).choose_spec)

lemma amplitude_eq (P : ℝ → GaugeField N) (c : SU2 → ℝ) (t : ℝ) :
    amplitude c (P t) 1 = wilsonWeight 0 c (minimizer P t) := by
  rw [amplitude,mul_one]
  rfl

theorem cutoff_limit (K : Force.Collar c) (k : Tree.Tangent P A) :
    Tendsto (ThermalJet.quotient (fun t => Real.log (amplitude c (P t) 1))) (𝓝[≠] 0)
      (𝓝 (-(Tree.shift K * Tree.effective A / 8))) := by
  have ht := tangent_minimizer k
  have hh := (tendsto_finsetSum (Force.faces N)
    (fun p _ => Tree.cost_face K (ht.loop p) 0)).neg
  rw [← Finset.mul_sum,← Finset.sum_div] at hh
  rw [← Forest.optimum_energy,← Tree.total]
  have ha (x : ℝ) : Tree.shift K * (2*x) / 8 = (0/2+Tree.shift K)*(x/4) := by ring
  rw [ha]
  apply hh.congr'
  filter_upwards [Tree.Tangent.near K ht] with t he
  simp only [ThermalJet.quotient,amplitude_eq,ht.cold,Tree.log_cold K,Tree.log_split K _ he,
    ← Finset.sum_div,Finset.sum_sub_distrib,← neg_div,neg_sub]

end ChargeLimit.Fluctuation
