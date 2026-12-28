import SlaterEstimate

/-!
# Two and three missing contractions in the given noncommutative order
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
variable {f : State n} {u v w t : Fields n}

def minorPair (u v x y : Fields n) : ℂ :=
  ⟪u,x⟫_ℂ*⟪v,y⟫_ℂ-⟪u,y⟫_ℂ*⟪v,x⟫_ℂ

def minorTriple (u v w x y z : Fields n) : ℂ :=
  ⟪u,x⟫_ℂ*minorPair v w y z - ⟪u,y⟫_ℂ*minorPair v w x z + ⟪u,z⟫_ℂ*minorPair v w x y

theorem erase_insert (u x : Fields n) (f : State n) :
    eraseField u (insertField x f) = ⟪u,x⟫_ℂ • f - insertField x (eraseField u f) :=
  eq_sub_of_add_eq (field_car _ _ _)

theorem erase_one (p : eraseField u f = 0) (x : Fields n) :
    eraseField u (insertField x f) = ⟪u,x⟫_ℂ • f := by rw [erase_insert,p,map_zero,sub_zero]

theorem erase_two (p : eraseField u f = 0) (x y : Fields n) :
    eraseField u (insertField x (insertField y f)) =
      ⟪u,x⟫_ℂ • insertField y f - ⟪u,y⟫_ℂ • insertField x f := by
  rw [erase_insert,erase_one p,map_smul]

theorem strip_two (p : eraseField u f = 0) (q : eraseField v f = 0) (x y : Fields n) :
    strip [u,v] (insertField x (insertField y f)) = minorPair u v x y • f := by
  change eraseField v (eraseField u _) = _
  rw [erase_two p,map_sub,map_smul,map_smul,erase_one q,erase_one q,
    smul_smul,smul_smul,minorPair,sub_smul]

theorem erase_three (p : eraseField u f = 0) (x y z : Fields n) :
    eraseField u (insertField x (insertField y (insertField z f))) =
      ⟪u,x⟫_ℂ • insertField y (insertField z f) -
      (⟪u,y⟫_ℂ • insertField x (insertField z f) - ⟪u,z⟫_ℂ • insertField x (insertField y f)) := by
  rw [erase_insert,erase_two p,map_sub,map_smul,map_smul]

theorem strip_three (p : eraseField u f = 0) (q : eraseField v f = 0)
    (r : eraseField w f = 0) (x y z : Fields n) :
    strip [u,v,w] (insertField x (insertField y (insertField z f))) = minorTriple u v w x y z • f := by
  rw [strip_cons,erase_three p]
  simp only [map_sub,map_smul,strip_two q r,smul_smul,minorTriple,add_smul,sub_smul]
  abel

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.erase_insert
#print axioms XuGap.MagneticGrid.erase_one
#print axioms XuGap.MagneticGrid.erase_two
#print axioms XuGap.MagneticGrid.strip_two
#print axioms XuGap.MagneticGrid.erase_three
#print axioms XuGap.MagneticGrid.strip_three
