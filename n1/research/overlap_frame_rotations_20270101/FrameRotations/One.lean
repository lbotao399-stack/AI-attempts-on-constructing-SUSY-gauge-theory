import FrameRotations.Defining

/-! No single group element suffices uniformly, even in one fixed polynomial representation with constant coordinates. This does not rule out an unrelated intertwiner. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
namespace FrameRotations

def constant (a : G) : ℕ → Plane ≃ₗ[ℂ] Plane := fun _ =>
  LinearEquiv.ofLinear (defining a) (defining a⁻¹)
    (show defining a * defining a⁻¹ = 1 by rw [← map_mul,mul_inv_cancel,map_one])
    (show defining a⁻¹ * defining a = 1 by rw [← map_mul,inv_mul_cancel,map_one])

theorem constant_iff (a g : G) :
    Columns (transported (constant a) (defining g)) (defining g) ↔
    Commute (defining a) (defining g) := by
  constructor
  · intro c
    apply LinearMap.ext
    intro v
    let e := constant a 0
    have t : transported (constant a) (defining g) 0 (e v) = defining g (e v) :=
      tendsto_nhds_unique tendsto_const_nhds (c.all (e v))
    change e (defining g (e.symm (e v))) = defining g (e v) at t
    rwa [LinearEquiv.symm_apply_apply] at t
  · intro c j
    have t (v : Plane) : ∀ i, transported (constant a) (defining g) i v = defining g v := by
      intro i
      let e := constant a i
      change e (defining g (e.symm v)) = _
      have b : e (defining g (e.symm v)) = defining g (e (e.symm v)) :=
        LinearMap.congr_fun c.eq (e.symm v)
      exact b.trans (congrArg (defining g) (e.apply_symm_apply v))
    exact tendsto_const_nhds.congr (fun i => (t _ i).symm)

theorem one_fails (g : G) : ∃ a : G,
    Columns (transported (constant a) (defining g)) (defining g) ∧
    ¬(Columns (transported (constant a) (defining first.1)) (defining first.1) ∧
      Columns (transported (constant a) (defining second.1)) (defining second.1)) := by
  obtain ⟨u,v,b⟩ := noncommuting
  have find : ∃ a : G, Commute (defining a) (defining g) ∧
      ∃ z : G, ¬Commute (defining a) (defining z) := by
    by_cases q : Commute (defining g) (defining u)
    · exact ⟨u,q.symm,v,b⟩
    · exact ⟨g,Commute.refl _,u,q⟩
  obtain ⟨a,c,z,k⟩ := find
  exact ⟨a,(constant_iff a g).mpr c,fun h => k ((constant_iff a z).mp
    (two_columns (constant a) defining_pol defining_pol h.1 h.2 z))⟩

end FrameRotations

#print axioms FrameRotations.constant_iff
#print axioms FrameRotations.one_fails
