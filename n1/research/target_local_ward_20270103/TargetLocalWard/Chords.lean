import TargetLocalWard.Period
import TargetLocalWard.Sections
import TargetLocalWard.Ward

/-! A common set of physical loops tests exactness in every link direction. No connectedness or cut assumption is made. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology Paper
variable {N : ℕ+}
variable {P : Set (Edge N)} {v w z : Lattice N}
theorem shift_period (p : Route P v z) (h : z = w) :
    (h ▸ p : Route P v w).period = p.period := by
  subst w
  rfl

theorem move_start (p : Route P z v) (h : z = w) :
    (h ▸ p : Route P w v).period = p.period := by
  subst w
  rfl

def potential (P : Set (Edge N)) (u : Line N) (v : Lattice N) := (spoke P v).period u

theorem circuit_eval {e : Edge N} (he : e ∈ P) (u : Line N) :
    (circuit he).period u = u e - gradient (potential P u) e := by
  unfold circuit
  simp only [Route.period,add_apply,move_start,neg_apply,ContinuousLinearMap.proj_apply,
    gradient,potential]
  ring

theorem exact_iff (P : Set (Edge N)) (u : Line N) :
    Matched P u ↔ ∀ e, ∀ he : e ∈ P, (circuit he).period u = 0 := by
  constructor
  · rintro ⟨b,hb⟩ e he
    rw [(circuit he).telescopes hb,sub_self]
  · intro h
    refine ⟨potential P u,fun e he => sub_eq_zero.mp ?_⟩
    rw [← circuit_eval he,h]

theorem exact_iff_all (P : Set (Edge N)) (u : Line N) :
    Matched P u ↔ ∀ v : Lattice N, ∀ p : Route P v v, p.period u = 0 := by
  constructor
  · rintro ⟨b,hb⟩ v p
    rw [p.telescopes hb,sub_self]
  · exact fun h => (exact_iff P u).mpr fun e he => h e.1 (circuit he)

end
end TargetLocalWard

#print axioms TargetLocalWard.shift_period
#print axioms TargetLocalWard.move_start
#print axioms TargetLocalWard.potential
#print axioms TargetLocalWard.circuit_eval
#print axioms TargetLocalWard.exact_iff
#print axioms TargetLocalWard.exact_iff_all
