import TargetLocalWard.ExactAxis
import TargetLocalWard.ExponentialTurn

/-! The two concrete SU(2) charts. The arguments below need their common exact axis and half-turn identities, with no differentiable change-of-chart hypothesis. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology Paper
variable {N : ℕ+}
structure Chart (N : ℕ+) where
  field : Frame N → GaugeField N
  at_zero : field 0 = 1
  on_axis : ∀ a u e, field (axis a u) e = arc a (u e)
  on_turn : ∀ a x, gaugeTransform (fun _ => pole a) (field x) = field (turn a x)

def ordered (N : ℕ+) : Chart N := ⟨links,links_zero,links_axis,turn_eq⟩

def exponential (N : ℕ+) : Chart N := ⟨exponentiate,expo_zero,exp_axis,turn_expo⟩

theorem agree_on_axis (ρ σ : Chart N) (a : Fin 3) (u : Line N) :
    ρ.field (axis a u) = σ.field (axis a u) := by
  funext e
  rw [ρ.on_axis,σ.on_axis]

end
end TargetLocalWard

#print axioms TargetLocalWard.Chart
#print axioms TargetLocalWard.ordered
#print axioms TargetLocalWard.exponential
#print axioms TargetLocalWard.agree_on_axis
