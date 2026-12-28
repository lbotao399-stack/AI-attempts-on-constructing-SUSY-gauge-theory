import ReflectedPath

/-!
# A single transport comparison for restriction, localization and commutators
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Module Finset
open XuGap.ActualMagneticSignedPaths (Step)
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {R : E →ₗ[ℂ] F} {T : Directions E} {S : Directions F} {b : ℝ}

def movePrice (R : E →ₗ[ℂ] F) (T : UnitaryStep E) (S : UnitaryStep F) (b : ℝ) : Prop :=
  ∀ u, ‖R (T u) - S (R u)‖ ≤ b*‖u‖

def stepPrice (R : E →ₗ[ℂ] F) (T : Directions E) (S : Directions F) (b : ℝ) : Prop :=
  ∀ i, movePrice R (T i) (S i) b

theorem inverse_move {U : UnitaryStep E} {V : UnitaryStep F} (a : movePrice R U V b) :
    movePrice R U.symm V.symm b := by
  intro u
  have q := a (U.symm u)
  rw [U.apply_symm_apply,U.symm.norm_map,norm_sub_rev] at q
  rw [←V.norm_map (R _ - _),map_sub,V.apply_symm_apply]
  exact q

theorem signed_move (a : stepPrice R T S b) (s : Step) :
    movePrice R (moveOne T s) (moveOne S s) b := by
  rw [moveOne,moveOne]
  split_ifs
  · exact a _
  · exact inverse_move (a _)

theorem walk_move (a : stepPrice R T S b) (l : List Step) (u : E) :
    ‖R (ride T l u) - ride S l (R u)‖ ≤ l.length*(b*‖u‖) := by
  induction l with
  | nil => simp [ride_nil]
  | cons s l ih =>
    rw [ride_cons,ride_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm (_*_) (b*‖u‖)]
    have q := signed_move a s (ride T l u)
    rw [LinearIsometryEquiv.norm_map] at q
    refine (norm_sub_le_norm_sub_add_norm_sub _ (moveOne S s (R (ride T l u))) _).trans
      (add_le_add q ?_)
    rw [←map_sub,LinearIsometryEquiv.norm_map]
    exact ih

theorem move_delta (a : stepPrice R T S b) (i : Fin 4) (u : E) :
    ‖R (delta (T i) u) - delta (S i) (R u)‖ ≤ b*‖u‖ := by
  rw [delta,delta,map_sub,sub_sub_sub_cancel_right]
  exact a i u

theorem zero_price {U : UnitaryStep E} {V : UnitaryStep F}
    (a : ∀ u, R (U u) = V (R u)) : movePrice R U V 0 := by
  intro u
  rw [a,sub_self,norm_zero,zero_mul]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.inverse_move
#print axioms XuGap.MagneticGrid.signed_move
#print axioms XuGap.MagneticGrid.walk_move
#print axioms XuGap.MagneticGrid.move_delta
#print axioms XuGap.MagneticGrid.zero_price
