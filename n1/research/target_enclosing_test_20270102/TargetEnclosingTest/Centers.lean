import TargetEnclosingTest.Family

/-! For the unit-scale test, the mixed derivatives are continuous in all centers, through collisions as well. -/

namespace TargetEnclosingTest
noncomputable section
open GoT Filter Topology
open scoped SchwartzMap LineDeriv ContDiff
local notation "I4" => Fin 4
local notation "Tst" => GoT.Test
variable {J : Type*} [Fintype J]
variable (A : Finset J) (a : I4 → ℂ)

theorem joint_potential (j : I4) :
    Joint (fun x => potential A x zero_lt_one a j) := by
  unfold Joint
  simp only [potential_apply,shape,inv_one,one_smul]
  have t : ContDiff ℝ ∞ (fun z : (J → E4) × E4 => parabola (a j) z.2) :=
    (parabola_smooth _).comp contDiff_snd
  exact t.mul (profile_smooth A)

theorem joint_first (i j k : I4) :
    Joint (fun x => d k (curl (potential A x zero_lt_one a) i j)) :=
  (((joint_potential A a j).derivative i).sub
    ((joint_potential A a i).derivative j)).derivative k

theorem joint_w (j : I4) : Joint (fun x => w (potential A x zero_lt_one a) j) :=
  joint_sum (F := fun i x => d i (curl (potential A x zero_lt_one a) i j))
    (fun i => joint_first A a i j i)

theorem joint_tensor (i j k : I4) :
    Joint (fun x => tensor A x zero_lt_one a i j k) :=
  Joint.times (1/2) <| ((Joint.times 3 (joint_first A a i j k)).sub
    (Joint.times (delta i k) (joint_w A a j))).add
      (Joint.times (delta j k) (joint_w A a i))

end
end TargetEnclosingTest

#print axioms TargetEnclosingTest.joint_potential
#print axioms TargetEnclosingTest.joint_first
#print axioms TargetEnclosingTest.joint_w
#print axioms TargetEnclosingTest.joint_tensor
