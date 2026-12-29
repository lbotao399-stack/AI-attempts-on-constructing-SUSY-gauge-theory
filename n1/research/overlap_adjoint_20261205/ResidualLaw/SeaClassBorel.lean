import ResidualLaw.SeaClasses

/-! The observed cell labels need no enumeration, sigma algebra,
or countability. It suffices to compare two labels measurably on
the same history. The finest assignment is included. -/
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

open PositiveHistory
variable (d : ℕ) {τ : Type*} [DecidableEq τ]
    (cell : Plan d → Ω → (Fin d → ℝ) → τ)
    (hc : ∀ p q (z y : Ω → Fin d → ℝ), Measurable z → Measurable y →
      MeasurableSet {ω | cell p ω (z ω) = cell q ω (y ω)})
    (w : Plan d → Ω → (Fin d → ℝ) → ℂ)
    (hw : ∀ p (z : Ω → Fin d → ℝ), Measurable z →
      Measurable fun ω => w p ω (z ω))
    (x y : Plan d → Ω → Fin d → ℝ → ℂ)
    (hx : ∀ p i (z : Ω → ℝ), Measurable z → Measurable fun ω => x p ω i (z ω))
    (hy : ∀ p i (z : Ω → ℝ), Measurable z → Measurable fun ω => y p ω i (z ω))
local notation "H" => (fun ω => sea_height_set r (links ω))
local notation "S" => (fun ω => Fintype.piFinset (fun _ : Fin d => sea_height_set r (links ω)))

def sea_class_variation (ω : Ω) :=
  ∑ q ∈ plans d, ∑ f ∈ S ω,
    ‖∑ p ∈ plans d, binDelta d H cell w x y p ω (cell q ω f)‖ /
      sea_multiplicity (plans d) (S ω) (fun p g => cell p ω g) (cell q ω f)

omit [MeasurableSpace Ω] in
theorem sea_class_variation_eq (t : Ω → Finset τ) (ω : Ω)
    (cover : ∀ p ∈ plans d, ∀ f ∈ S ω, cell p ω f ∈ t ω) :
    sea_class_variation r links d cell w x y ω = variation d H cell w x y t ω := by
  symm
  refine sea_class_sum (plans d) (S ω) (fun p g => cell p ω g) (t ω)
    (fun b => ‖∑ p ∈ plans d, binDelta d H cell w x y p ω b‖) cover ?_
  intro b hb
  rw [norm_eq_zero]
  refine sum_eq_zero fun p hp => ?_
  rw [binDelta,sum_filter]
  exact sum_eq_zero fun f hf => if_neg (hb p hp f hf)

include hl hc in
theorem sea_multiplicity_measurable (q : Plan d) (z : Ω → Fin d → ℝ) (hz : Measurable z) :
    Measurable fun ω =>
      sea_multiplicity (plans d) (S ω) (fun p g => cell p ω g) (cell q ω (z ω)) := by
  refine Finset.measurable_sum _ fun p _ => ?_
  exact sea_history_joint r links hl
    (fun ω g => if cell p ω g = cell q ω (z ω) then (1:ℝ) else 0)
    (fun y h => Measurable.ite (hc p q y z h hz) measurable_const measurable_const)

include hl hc hw hx hy in
theorem sea_bin_measurable (p q : Plan d) (z : Ω → Fin d → ℝ) (hz : Measurable z) :
    Measurable fun ω => binDelta d H cell w x y p ω (cell q ω (z ω)) := by
  simp only [binDelta,sum_filter]
  refine sea_history_joint r links hl (ι:=Fin d) (fun ω g =>
    if cell p ω g = cell q ω (z ω)
    then w p ω g * ((∏ i, x p ω i (g i)) - ∏ i, y p ω i (g i))
    else 0) ?_
  intro g hg
  exact Measurable.ite (hc p q g z hg hz) ((hw p g hg).mul
    ((Finset.measurable_prod univ fun i _ => hx p i _ (measurable_pi_iff.mp hg i)).sub
      (Finset.measurable_prod univ fun i _ => hy p i _ (measurable_pi_iff.mp hg i)))) measurable_const

include hl hc hw hx hy in
theorem sea_class_measurable : Measurable (sea_class_variation r links d cell w x y) := by
  refine Finset.measurable_sum _ fun q _ => ?_
  refine sea_history_joint r links hl (ι:=Fin d) (fun ω g =>
    ‖∑ p ∈ plans d, binDelta d H cell w x y p ω (cell q ω g)‖ /
      sea_multiplicity (plans d) (S ω) (fun p f => cell p ω f) (cell q ω g)) ?_
  intro z hz
  exact (Finset.measurable_sum _ fun p _ =>
    sea_bin_measurable r links hl d cell hc w hw x y hx hy p q z hz).norm.div
      (sea_multiplicity_measurable r links hl d cell hc q z hz)

#print axioms XuGap.sea_class_variation
#print axioms XuGap.sea_class_variation_eq
#print axioms XuGap.sea_multiplicity_measurable
#print axioms XuGap.sea_bin_measurable
#print axioms XuGap.sea_class_measurable
end XuGap
