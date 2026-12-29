import VisibleModes.VisibleIntegral

/-! A finite list of actual source rows and signed coefficients
on the same draw. The total coefficient cost can depend on the stage. -/
noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Matrix Module Finset MeasureTheory Filter Topology
namespace XuGap
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied
set_option maxHeartbeats 3000000
set_option maxRecDepth 5200

structure VisibleFamily (s : ActualU1ResidualStage) (n : ℕ) (Ω : Type*) [MeasurableSpace Ω]
    (ι : Type) where
  draw : SeaDraw s.reference Ω
  rows : ι → Ω → Matrix (Fin n) s.reference.slots ℂ
  coeff : ι → Ω → ℂ
  measurable : ∀ i j, Measurable fun ω => rows i ω j
  cm : ∀ i, Measurable (coeff i)

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {s : ActualU1ResidualStage}
    {ι : Type} [Fintype ι] (Y : VisibleFamily s n Ω ι)
local notation "R" => s.reference
local notation "a₀" => s.reference.spacing
local notation "μ" => PositiveHistory.sea s.reference Y.draw.law Y.draw.links s.mass

def VisibleFamily.source (ω : Ω) :=
  ∑ i, Y.coeff i ω * visible_full s (Y.draw.links ω) (Y.rows i ω)

def VisibleFamily.low (b : ℝ) (ω : Ω) :=
  ∑ i, Y.coeff i ω * visible_low s (Y.draw.links ω) (Y.rows i ω) b

def VisibleFamily.weight (ω : Ω) :=
  ∑ i, ‖Y.coeff i ω * visible_full s (Y.draw.links ω) (Y.rows i ω)‖

def VisibleFamily.hit (b : ℝ) := {ω | Y.low b ω ≠ 0}

def visible_price (k : ℕ) (P ρ : ℝ) :=
  P * (visible_count k * (P^2 / ρ)^(k/2))

def VisibleFamily.budget (P : ℝ) : Prop :=
  ∀ ω, gaugeDensity s.reference.beta (Y.draw.links ω) ≠ 0 →
    (∑ i, ‖Y.coeff i ω‖) ≤ P ∧
    ∀ i j, rowLength (Y.rows i ω j) ≤ Real.sqrt a₀ * P

theorem VisibleFamily.source_borel : Measurable Y.source :=
  Finset.measurable_sum _ fun i _ =>
    (Y.cm i).mul (visible_full_borel s Y.draw (Y.rows i) (Y.measurable i))

theorem VisibleFamily.low_borel (b : ℝ) : Measurable (Y.low b) :=
  Finset.measurable_sum _ fun i _ =>
    (Y.cm i).mul (visible_low_borel s Y.draw (Y.rows i) (Y.measurable i) b)

theorem VisibleFamily.weight_borel : Measurable Y.weight :=
  Finset.measurable_sum _ fun i _ =>
    ((Y.cm i).mul (visible_full_borel s Y.draw (Y.rows i) (Y.measurable i))).norm

theorem VisibleFamily.hit_borel (b : ℝ) : MeasurableSet (Y.hit b) :=
  (Y.low_borel b) (measurableSet_singleton 0).compl

theorem VisibleFamily.dominates (ω : Ω) : ‖Y.source ω‖ ≤ Y.weight ω :=
  norm_sum_le _ _

theorem VisibleFamily.nonneg (ω : Ω) : 0 ≤ Y.weight ω :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

#print axioms XuGap.VisibleFamily
#print axioms XuGap.VisibleFamily.source
#print axioms XuGap.VisibleFamily.low
#print axioms XuGap.VisibleFamily.weight
#print axioms XuGap.VisibleFamily.hit
#print axioms XuGap.visible_price
#print axioms XuGap.VisibleFamily.budget
#print axioms XuGap.VisibleFamily.source_borel
#print axioms XuGap.VisibleFamily.low_borel
#print axioms XuGap.VisibleFamily.weight_borel
#print axioms XuGap.VisibleFamily.hit_borel
#print axioms XuGap.VisibleFamily.dominates
#print axioms XuGap.VisibleFamily.nonneg
end XuGap
