import FrameRotations.Average

/-! Extending a change of coordinates by the identity on an invariant complement. No inner product on the unknown label space enters the construction. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
namespace FrameRotations

variable {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  (j : X →ₗ[ℂ] Y) (p : Y →ₗ[ℂ] X) (a : X ≃ₗ[ℂ] X)

def liftChange : Module.End ℂ Y :=
  LinearMap.id + j ∘ₗ (a.toLinearMap - LinearMap.id) ∘ₗ p

theorem lift_apply (y : Y) : liftChange j p a y = y + j (a (p y) - p y) := rfl

variable {j p} (t : ∀ x, p (j x) = x)

include t in
theorem lift_cancel (y : Y) : liftChange j p a.symm (liftChange j p a y) = y := by
  rw [lift_apply,lift_apply]
  simp only [map_add,t,add_sub_cancel,add_sub_cancel_right,LinearEquiv.symm_apply_apply]
  rw [map_sub,map_sub]
  abel

def extendChange (t : ∀ x, p (j x) = x) : Y ≃ₗ[ℂ] Y :=
  { liftChange j p a with
    invFun := liftChange j p a.symm
    left_inv := lift_cancel a t
    right_inv := lift_cancel a.symm t }

theorem extend_step (x : X) : extendChange a t (j x) = j (a x) := by
  change j x + j (a (p (j x)) - p (j x)) = _
  rw [t,← map_add,add_sub_cancel]

theorem extend_commutes (u : Module.End ℂ X) (v : Module.End ℂ Y)
    (e : ∀ x, v (j x) = j (u x)) (d : ∀ y, p (v y) = u (p y))
    (c : ∀ x, a (u x) = u (a x)) (y : Y) :
    extendChange a t (v y) = v (extendChange a t y) := by
  change liftChange j p a (v y) = v (liftChange j p a y)
  rw [lift_apply,lift_apply,map_add,e,map_sub u,d,c]

end FrameRotations

#print axioms FrameRotations.lift_apply
#print axioms FrameRotations.lift_cancel
#print axioms FrameRotations.extend_step
#print axioms FrameRotations.extend_commutes
