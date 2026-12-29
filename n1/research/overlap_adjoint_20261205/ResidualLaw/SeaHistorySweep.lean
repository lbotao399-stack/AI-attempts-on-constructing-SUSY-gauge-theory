import ResidualLaw.SeaAssignments

/-! Pull back the finite spectral sweep to an arbitrary auxiliary
history. Each term may depend on the full history. -/
noncomputable section
open Finset MeasureTheory
open scoped Matrix BigOperators
namespace XuGap
open OriginalMeasure OriginalMeasure.Occupied ActualFiniteSU2OverlapU01
set_option maxHeartbeats 3600000
set_option maxRecDepth 5900
variable (r : ActualU1FiniteRegulator)

open Filter Topology
variable {Ω : Type*} [MeasurableSpace Ω]
    (links : Ω → r.gaugeConfig) (hl : Measurable links)

variable {E : Type} [AddCommMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E]
    (F : Ω → ℝ → E)
    (hF : ∀ z : Ω → ℝ, Measurable z → Measurable fun ω => F ω (z ω))

include hl hF in
theorem sea_history_sweep (k : ℕ) {b : r.gaugeConfig → ℝ} (hb : Measurable b) :
    Measurable (fun ω => readBelow (heights r (links ω)) (F ω) k (b (links ω))) := by
  induction k generalizing b with
  | zero =>
    simp only [readBelow]
    exact measurable_const
  | succ k ih =>
    have m := lastBelow_measurable r hb
    simp only [readBelow]
    exact Measurable.ite (measurableSet_lt measurable_const (m.comp hl))
      ((ih m).add (hF _ (m.comp hl))) measurable_const

variable [MetricSpace E] [BorelSpace E]

include hl hF in
theorem sea_history_total :
    Measurable (fun ω => ∑ t ∈ heights r (links ω), F ω t) := by
  simp only [total_with_origin]
  refine Measurable.add ?_ (Measurable.ite (hl (atom_origin_set r))
    (hF _ measurable_const) measurable_const)
  let f := fun k ω => readBelow (heights r (links ω)) (F ω) k 2
  have m : ∀ k, Measurable (f k) := fun k =>
    sea_history_sweep r links hl F hF k (b := fun _ => 2) measurable_const
  apply measurable_of_tendsto_metrizable m
  rw [tendsto_pi_nhds]
  intro ω
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (positiveHeights r (links ω)).card] with k hk
  exact (readBelow_eq (heights r (links ω)) 2 (F ω) k hk).symm

def sea_height_set (U : r.gaugeConfig) := (heights r U).image Real.sqrt

include hl hF in
theorem sea_history_height_sum :
    Measurable (fun ω => ∑ c ∈ sea_height_set r (links ω), F ω c) := by
  have a (ω : Ω) : (∑ c ∈ sea_height_set r (links ω), F ω c) =
      ∑ t ∈ heights r (links ω), F ω (Real.sqrt t) := by
    refine sum_image ?_
    intro x hx y hy e
    have p := congrArg (fun t : ℝ => t^2) e
    exact (Real.sq_sqrt (heights_unit r hx).1).symm.trans
      (p.trans (Real.sq_sqrt (heights_unit r hy).1))
  simp_rw [a]
  exact sea_history_total r links hl (fun ω t => F ω (Real.sqrt t))
    (fun _ hz => hF _ (Real.continuous_sqrt.measurable.comp hz))

include hl in
theorem sea_history_joint {ι : Type} [Fintype ι] [DecidableEq ι]
    (G : Ω → (ι → ℝ) → E)
    (hG : ∀ z : Ω → ι → ℝ, Measurable z → Measurable fun ω => G ω (z ω)) :
    Measurable (fun ω => ∑ σ ∈ Fintype.piFinset
      (fun _ : ι => sea_height_set r (links ω)), G ω σ) :=
  sea_joint_borel (fun ω => sea_height_set r (links ω)) G hG fun F hF => sea_history_height_sum r links hl F hF

#print axioms XuGap.sea_history_sweep
#print axioms XuGap.sea_history_total
#print axioms XuGap.sea_height_set
#print axioms XuGap.sea_history_height_sum
#print axioms XuGap.sea_history_joint
end XuGap
