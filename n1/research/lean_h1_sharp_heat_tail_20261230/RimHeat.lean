import RimClaim

/-!
# Physical heat readout normalized by the sharp exponent
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.SlowEdge
variable {T : Theory}

def HeatReading : Prop :=
  ∀ (ν : Measure ℝ) (e t : ℝ),
    read ν e t = Real.exp (t * e) * ∫ u, Real.exp (-(t*u)) ∂ν

#print axioms GoT.SlowEdge.HeatReading
end GoT.SlowEdge
