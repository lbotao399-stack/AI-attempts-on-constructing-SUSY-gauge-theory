import TargetLocalWard.Route
import TargetLocalWard.Winding

/-! A fixed closed word measures the square of its real period exactly. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology Paper
variable {N : ℕ+}
variable {P : Set (Edge N)} {v w z : Lattice N}
theorem Route.telescopes (p : Route P v w) {u : Line N} {b : Lattice N → ℝ}
    (h : ∀ e ∈ P, u e = gradient b e) : p.period u = b v - b w := by
  induction p with
  | stay => simp [Route.period]
  | link e he => exact h e he
  | back p hp => simp only [Route.period,neg_apply,hp]; ring
  | join p q hp hq => simp only [Route.period,add_apply,hp,hq]; ring

theorem Route.evaluate (p : Route P v w) (ρ : Chart N) (a : Fin 3) (u : Line N) :
    p.hol (ρ.field (axis a u)) = arc a (p.period u) := by
  induction p with
  | stay => simp [Route.period,Route.hol,arc_zero]
  | link e _ => exact ρ.on_axis _ _ _
  | back p hp => simp only [Route.hol,hp,inverse_arc,Route.period,neg_apply]
  | join p q hp hq =>
    simp only [Route.hol,hp,hq,←arc_add,Route.period,add_apply]

def Route.probe (p : Route P v v) (U : GaugeField N) := deficit (p.hol U)

theorem Route.probe_law (p : Route P v v) (ρ : Chart N) : PatchLaw ρ P p.probe := by
  apply of_invariant
  · intro g U
    rw [Route.probe,p.gauge,class_function]
    rfl
  · intro U V h
    exact congrArg deficit (p.localizes _ _ h)

theorem Route.probe_smooth (p : Route P v v) :
    ContDiff ℝ 6 (readField (ordered N) p.probe) := p.smooth.read

theorem Route.square (p : Route P v v) (a : Fin 3) (u : Line N) :
    hess (readField (ordered N) p.probe) (axis a u) (axis a u) = (p.period u)^2 := by
  apply cosine_direction (p.probe_smooth.of_le (by norm_num)).contDiffAt
  intro t
  rw [← map_smul,readField,Route.probe,p.evaluate,deficit_arc,map_smul,smul_eq_mul,mul_comm]

end
end TargetLocalWard

#print axioms TargetLocalWard.Route.telescopes
#print axioms TargetLocalWard.Route.evaluate
#print axioms TargetLocalWard.Route.probe
#print axioms TargetLocalWard.Route.probe_law
#print axioms TargetLocalWard.Route.probe_smooth
#print axioms TargetLocalWard.Route.square
