import ChargeLimit.CoordinateSeed
import ChargeLimit.CoordinateTrial

/-! One comparison principle for the classical cost and the actual log-weight cost on its positive support. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Coordinates
open Tree (Vec Mat)
variable {g h : SU2} {u v : Vec}

open Force (chord)
open Forest (linkSq)
variable {V : GaugeField N} {U : GaugeField (N*2)}

structure Form (L : Bounds c) where
  s : ℝ
  hs : |s| ≤ L.radius
  cost : ∀ {N : ℕ+}, GaugeField (N*2) → ℝ
  live : ∀ {N : ℕ+}, GaugeField (N*2) → Prop
  reserve : ∀ {N : ℕ+} (U : GaugeField (N*2)), live U → Tree.wilson U ≤ 2 * cost U
  chart : ∀ {N : ℕ+} (X : Field N), ‖X‖ ≤ L.radius →
    live (field X) ∧ cost (field X) = action c s X - action c s (0:Field N)
  invariant : ∀ {N : ℕ+} (U : GaugeField (N*2)), cost (Forest.reduce U) = cost U
  supported : ∀ {N : ℕ+} (U : GaugeField (N*2)), live U → live (Forest.reduce U)

variable (L : Bounds c)

def classical : Form L where
  s := 0
  hs := L.zero_le
  cost := Tree.wilson
  live := fun _ => True
  reserve U _ := by linarith [Optimum.nonnegative U]
  chart X _ := ⟨trivial,by rw [Bounds.zero_action,sub_zero,Chart.classical]⟩
  invariant := Forest.reduce_wilson
  supported := fun _ _ => trivial

def weighted {K : Force.Collar c} (hb : Optimum.Large K β) (hs : |4/β| ≤ L.radius) :
    Form L where
  s := 4/β
  hs := hs
  cost := Tree.rate β c
  live := fun U => 0 < wilsonWeight β c U
  reserve _ hu := Optimum.reserve K hb hu
  chart X hx := by
    have hw := L.weight hb.positive hs hx
    refine ⟨hw.1,?_⟩
    rw [hw.2,(L.weight hb.positive hs L.origin).2,field_zero,Tree.rate]
    ring
  invariant U := by rw [Tree.rate,Optimum.reduced_weight L.valid,Tree.rate]
  supported U hu := by rwa [Optimum.reduced_weight L.valid]

theorem large (K : Force.Collar c) : ∀ᶠ β in atTop,
    Optimum.Large K β ∧ |4/β| ≤ L.radius := by
  have h := Thermal.Vacuum.scaling.abs
  rw [abs_zero] at h
  exact (Optimum.large K).and (h.eventually (ge_mem_nhds L.pos))

end Coordinates

end ChargeLimit.Chart
