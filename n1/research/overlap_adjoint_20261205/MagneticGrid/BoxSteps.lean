import BothTransform

/-!
# The rows and the two seam characters in ordinary coordinates
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Module Submodule Finset
variable {n r m : ℕ} [NeZero n]
open XuGap.NativeFourier947 (stdChar_norm stdChar_star)
open XuGap.MagneticSpin947 (Spin)
open AddChar
variable {t d : ℕ} [NeZero r] [NeZero t]

def phaseEdge (m x y : ZMod n) := ZMod.stdAddChar (jump x m * y)

def firstEdge (m : ZMod n) : UnitaryStep (Layer n) :=
  weightedStep (Equiv.addRight ((1,0),(0,0))) (fun u => phaseEdge m u.1.1 u.1.2)
    (fun _ => stdChar_norm _)

def thirdEdge (m : ZMod n) : UnitaryStep (Layer n) :=
  weightedStep (Equiv.addRight ((0,0),(1,0))) (fun u => phaseEdge m u.2.1 u.2.2)
    (fun _ => stdChar_norm _)

def secondEdge (r n : ℕ) [NeZero n] [NeZero r] : UnitaryStep (Layer n) :=
  weightedStep (Equiv.addRight ((0,1),(0,0))) (fun u => star (rowPhase r u.1.1))
    (fun _ => by rw [norm_star,rowPhase_norm])

def fourthEdge (t n : ℕ) [NeZero n] [NeZero t] : UnitaryStep (Layer n) :=
  weightedStep (Equiv.addRight ((0,0),(0,1))) (fun u => rowPhase t u.2.1) (fun _ => rowPhase_norm _)

def boxSteps (_h : n=m*r) (_g : n=d*t) : Directions (Layer n) :=
  ![firstEdge (m:ZMod n),secondEdge r n,(thirdEdge (-(d:ZMod n))).symm,fourthEdge t n]

theorem firstEdge_apply (a : ZMod n) (u : Layer n) (x y z l : ZMod n) :
    firstEdge a u ((x,y),(z,l)) = phaseEdge a x y • u ((x+1,y),(z,l)) := by
  rw [firstEdge,weighted_apply,Equiv.coe_addRight]
  congr 1
  apply congrArg (asSite u)
  simp only [Prod.mk_add_mk,add_zero]

theorem thirdEdge_apply (a : ZMod n) (u : Layer n) (x y z l : ZMod n) :
    thirdEdge a u ((x,y),(z,l)) = phaseEdge a z l • u ((x,y),(z+1,l)) := by
  rw [thirdEdge,weighted_apply,Equiv.coe_addRight]
  congr 1
  apply congrArg (asSite u)
  simp only [Prod.mk_add_mk,add_zero]

theorem secondEdge_apply (u : Layer n) (x y z l : ZMod n) :
    secondEdge r n u ((x,y),(z,l)) = star (rowPhase r x) • u ((x,y+1),(z,l)) := by
  rw [secondEdge,weighted_apply,Equiv.coe_addRight]
  congr 1
  apply congrArg (asSite u)
  simp only [Prod.mk_add_mk,add_zero]

theorem fourthEdge_apply (u : Layer n) (x y z l : ZMod n) :
    fourthEdge t n u ((x,y),(z,l)) = rowPhase t z • u ((x,y),(z,l+1)) := by
  rw [fourthEdge,weighted_apply,Equiv.coe_addRight]
  congr 1
  apply congrArg (asSite u)
  simp only [Prod.mk_add_mk,add_zero]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.firstEdge_apply
#print axioms XuGap.MagneticGrid.thirdEdge_apply
#print axioms XuGap.MagneticGrid.secondEdge_apply
#print axioms XuGap.MagneticGrid.fourthEdge_apply
