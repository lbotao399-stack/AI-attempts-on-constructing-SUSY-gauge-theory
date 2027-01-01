import ChargeLimit.JetActual

/-! A single lower bound for the whole recentered family on the entire integration domain. -/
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

lemma moving (h : SmoothPath P) (k : Tree.Tangent P A) :
    Moving (rise P) (front c P) (4*T.constant)⁻¹ := by
  have hc := T.constant_pos
  have hx : 0 < 4 * T.constant := by positivity
  refine ⟨rise_regular T h k,front_regular T h k,inv_pos.mpr hx,
    Eventually.of_forall fun _ => sub_self _,?_⟩
  filter_upwards [in_range T k] with t ht
  intro x
  rw [inv_mul_le_iff₀ hx,rise,origin]
  have hp := T.classical_gap ht.1 (TreeHaar.product (P t) (center (P t) * x))
  rw [(TreeHaar.fixed _ _).reduce_eq,← identify T ht.1,Gibbs.exact_distance,translated,
    Tree.wilson] at hp
  rw [energy,Laplace.action]
  linarith only [hp]

lemma match_scaled (hc : IsCutoff c) (P : ℝ → GaugeField N) (β t : ℝ) :
    ThermalJet.partition (rise P) (front c P) β t = scaled β c (P t) := by
  rw [scaled,translate β hc,ThermalJet.partition,ThermalJet.integralTerm,
    ThermalJet.scale,mul_assoc]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [ThermalJet.raw,front,rise,origin]
  rw [show -β * (energy (P t) x - Optimum.minimum (P t) / 4) =
      β * (Optimum.minimum (P t) / 4) + -β * energy (P t) x by ring,Real.exp_add]
  ring

include T in
theorem scaled_expansion (h : SmoothPath P) (k : Tree.Tangent P A) :
    Expansion (fun β t => scaled β c (P t)) :=
  (moving T h k).expansion.congr (Eventually.of_forall fun t β => match_scaled L.valid P β t)

end ChargeLimit.Fluctuation
