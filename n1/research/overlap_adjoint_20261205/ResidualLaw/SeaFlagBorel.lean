import ResidualLaw.SeaClassBorel

/-! Discharge the measurability premise in PositiveHistory.sparse_rows.
No assumption on labels outside the occupied equivalence classes. -/
noncomputable section
open Finset MeasureTheory Filter Topology
open scoped Matrix BigOperators
namespace XuGap
open OriginalMeasure ActualFiniteSU2OverlapU01 PositiveHistory
set_option maxHeartbeats 3800000
set_option maxRecDepth 6100
variable {Ω : Type*} [MeasurableSpace Ω]
    (s : ActualU1ResidualStage) (μ : Measure Ω)
    (links : Ω → s.reference.gaugeConfig) (hl : Measurable links)
local notation "R" => s.reference
local notation "ν" => sea s.reference μ links s.mass

variable (d : ℕ) (z z' : Ω → Fin (2*d) → s.reference.slots → ℂ)
    (hz : ∀ j, Measurable fun ω => z ω j)
    (hz' : ∀ j, Measurable fun ω => z' ω j)
    (k : Plan d → Ω → ℝ → Fin (2*d) → Fin (2*d) → Bool × Bool)
    (hk : ∀ p i j (a : Ω → ℝ), Measurable a →
      Measurable fun ω => k p ω (a ω) i j)

def sea_flag_extension (p : Plan d) (ω : Ω) (i : Fin d) (c : ℝ) : ℂ :=
  entries d p id (fun v u =>
    sea_read_extension R s.mass (links ω) c (k p ω c v u) (z ω v) (z ω u)) i

omit [MeasurableSpace Ω] in
theorem sea_flag_active (ω : Ω) (h : gaugeDensity s.reference.beta (links ω) ≠ 0)
    (p : Plan d) :
    sea_flag_extension s links d z k p ω = flagged s links d z k p ω := by
  funext i c
  simp only [sea_flag_extension,flagged,sea_read_active R s.mass (links ω) h]

include hl hz hk in
theorem sea_flag_borel (p : Plan d) (i : Fin d) (a : Ω → ℝ) (ha : Measurable a) :
    Measurable fun ω => sea_flag_extension s links d z k p ω i (a ω) := by
  obtain ⟨v,u,h⟩ := positions d p id i
  have m := sea_read_borel R links hl s.mass ha (hk p v u a ha) (hz v) (hz u)
  unfold sea_flag_extension
  rcases h with h|h
  · simp_rw [h]
    exact m
  · simp_rw [h]
    exact m.neg

variable {τ : Type*} [DecidableEq τ]
    (cell : Plan d → Ω → (Fin d → ℝ) → τ)
    (hc : ∀ p q (f g : Ω → Fin d → ℝ), Measurable f → Measurable g →
      MeasurableSet {ω | cell p ω (f ω) = cell q ω (g ω)})
    (w : Plan d → Ω → (Fin d → ℝ) → ℂ)
    (hw : ∀ p (f : Ω → Fin d → ℝ), Measurable f →
      Measurable fun ω => w p ω (f ω))
    (t : Ω → Finset τ)
    (cover : ∀ ω, gaugeDensity s.reference.beta (links ω) ≠ 0 →
      ∀ p ∈ plans d, ∀ f ∈ Fintype.piFinset (fun _ : Fin d => heights (links ω)),
        cell p ω f ∈ t ω)

include hl hz hz' hk hc hw cover in
theorem sea_flag_error_borel :
    AEStronglyMeasurable (flagError s links d z z' k cell w t) ν := by
  have m := sea_class_measurable R links hl d cell hc w hw
    (sea_flag_extension s links d z k) (sea_flag_extension s links d z' k)
    (sea_flag_borel s links hl d z hz k hk) (sea_flag_borel s links hl d z' hz' k hk)
  refine m.aestronglyMeasurable.congr ?_
  filter_upwards [stage_admitted s μ links hl] with ω h
  have e : sea_height_set R (links ω) = heights (links ω) :=
    (sea_history_heights R (links ω) h).symm
  have a := cover ω h
  rw [← e] at a
  rw [sea_class_variation_eq R links d cell w _ _ t ω a]
  simp only [flagError,variation,binDelta,Function.comp_apply,e,
    sea_flag_active s links d z k ω h,sea_flag_active s links d z' k ω h]

#print axioms XuGap.sea_flag_extension
#print axioms XuGap.sea_flag_active
#print axioms XuGap.sea_flag_borel
#print axioms XuGap.sea_flag_error_borel
end XuGap
