import ChargeLimit.ProbeSpin
import ChargeLimit.ProbeTame

/-! At centred backgrounds the auxiliary function intertwines colour rotation with a measure-preserving substitution. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace.Probe

open scoped ContDiff

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord Face faces)
open Chart (Box field slot link)
open Tree (Mat Vec)
open FreeHessian (shifted readL)
variable {N : ℕ+} {β r R s C K D κ : ℝ} {c : SU2 → ℝ} {X W : Chart.Field N}
  {V : GaugeField N} {Y : Links (Free N)} {p : Face N}
open Gibbs (m m_pos distSq dist_nonneg)
variable {H : Force.Collar c}


open Thermal.Model (twist rotate)

lemma turn_links (i : Spins) (X : Chart.Field N) (Y : Links (Free N)) :
    field ((turns N).act i X) * fill (1:GaugeField N) Y =
      rotate (group i)⁻¹ (field X * fill (1:GaugeField N) (twist (group i) Y)) := by
  rw [turn_field,Thermal.Model.base_twist]
  funext e
  simp only [Pi.mul_apply,Thermal.Model.rotate,gaugeTransform,inv_inv]
  group

lemma turn_action (i : Spins) (X : Chart.Field N) (Y : Links (Free N)) :
    shifted ((turns N).act i X) Y = shifted X (twist (group i) Y) := by
  rw [FreeHessian.shifted,turn_links,Thermal.Model.action_rotate]
  rfl

lemma twist_unit (g : SU2) : twist g (1:Links (Free N)) = 1 := by
  funext e
  simp [twist,TreeHaar.act,TreeHaar.cell]

lemma turn_centered (i : Spins) (hc : Centered X) : Centered ((turns N).act i X) := by
  intro Y
  rw [turn_action,turn_action,twist_unit]
  exact hc _

theorem turn_raw (hc : Centered X) (H : Force.Collar c) (β : ℝ)
    (Y : Links (Free N)) (i : Spins) :
    raw H β Y ((turns N).act i X) = raw H β (twist (group i) Y) X := by
  rw [raw,raw,phase_eq (turn_centered i hc),phase_eq hc,turn_action,turn_action,
    twist_unit,actual_cut,actual_cut,turn_links]
  exact congrArg (fun z => z * _) ((wilsonFamily N 0 H.valid).invariant _ _)

def normMass (β : ℝ) (c : SU2 → ℝ) (V : GaugeField N) :=
  Real.exp (β * (Optimum.minimum V / 4)) * partition β c V

@[simp] lemma norm_zero (β : ℝ) (c : SU2 → ℝ) (N : ℕ+) :
    normMass β c (1:GaugeField N) = partition β c (1:GaugeField N) := by
  rw [normMass,Fluctuation.cold,zero_div,mul_zero,Real.exp_zero,one_mul]

end ChargeLimit.Laplace.Probe
