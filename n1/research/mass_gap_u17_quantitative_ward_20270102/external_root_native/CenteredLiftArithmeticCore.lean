import Lean.Elab.Tactic.Omega

/-! Exact signed nearest integer lift, positive tie. This core verifies
the coordinate arithmetic used by the actual centered decoder; the
native signed-path integration remains in the existing original donor. -/
namespace CenteredLiftArithmeticCore

def lift (n u : Nat) : Int :=
  if 2*u ≤ n then (u:Int) else (u:Int)-(n:Int)

theorem lift_succ (n u : Nat) (hn : 1 < n) (hu : u < n) :
    lift n ((u+1)%n) = lift n u + 1 -
      (if u=n/2 then (n:Int) else 0) := by
  by_cases hw : u+1=n
  · rw [hw,Nat.mod_self]
    unfold lift
    split <;> split <;> split <;> simp_all <;> omega
  · have hlt : u+1<n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    unfold lift
    split <;> split <;> split <;> simp_all <;> omega

theorem wrap_iff (n u:Nat) (_hn:1<n) (hu:u<n) :
    lift n u = (n/2:Nat) ↔ u=n/2 := by
  unfold lift
  split <;> simp_all <;> omega

end CenteredLiftArithmeticCore
#print axioms CenteredLiftArithmeticCore.lift_succ
#print axioms CenteredLiftArithmeticCore.wrap_iff
