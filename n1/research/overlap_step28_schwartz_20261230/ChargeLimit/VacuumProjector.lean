import ChargeLimit.SignedLaw

/-! The slack series is analytic. Use the same norm and convergent power series as Paper.Smooth at arbitrary finite order. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Vacuum
open Laplace (point Ambient)
open Tree (Tangent)
open Model (Smooth)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {V : GaugeField N}

open YM.CF
attribute [local instance] opCStarAlgebra
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

lemma series (m : ℕ) :
    ContDiffOn ℝ m (fun B : Op ι => ∑' k, SignScalar.c k • B^k) (Metric.eball 0 1) := by
  let p := FormalMultilinearSeries.ofScalars (Op ι) SignScalar.c
  have hr : (1:ENNReal) ≤ p.radius := by
    have h := p.le_radius_of_bound (r:=1) 1 fun k => by
      rw [FormalMultilinearSeries.ofScalars_norm]
      simpa using SignScalar.c_norm k
    simpa using h
  have h := (p.hasFPowerSeriesOnBall (one_pos.trans_le hr)).analyticOnNhd
  rw [show p.sum = fun B : Op ι => ∑' k, SignScalar.c k • B^k from
    FormalMultilinearSeries.ofScalarsSum_eq_tsum _] at h
  exact (h.mono (Metric.eball_subset_eball hr)).contDiffOn isOpen_eball.uniqueDiffOn

theorem projector_regular (m : ℕ) :
    ContDiffOn ℝ m (projector (n:=ι)) {X : Op ι | ‖slack X‖ < 1} := by
  have h : ContDiff ℝ m (slack (n:=ι)) := by unfold slack; fun_prop
  have he : ContDiffOn ℝ m (rsEval (n:=ι)) {X : Op ι | ‖slack X‖ < 1} := by
    refine (series m).comp h.contDiffOn fun X hx => ?_
    rw [Metric.mem_eball,edist_zero_right,← ofReal_norm]
    exact ENNReal.ofReal_lt_one.mpr hx
  unfold projector polarity
  exact (contDiffOn_const.add
    (((contDiff_id.const_smul (1/16:ℝ)).contDiffOn).mul he)).const_smul (1/2:ℝ)

theorem at_regular (m : ℕ) (cut : Lattice N) (h : Regular V) :
    ContDiffAt ℝ m (projector (n:=Component N)) (hermitianWilson cut V) :=
  (projector_regular m).contDiffAt (slack_open.mem_nhds (regular_slack cut V h))

end Vacuum

end ChargeLimit.Thermal
