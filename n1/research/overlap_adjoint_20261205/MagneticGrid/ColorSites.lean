import FlattenBox
import BoxSteps

/-!
# Bijections of every physical lattice site for the two charges and the neutral mode
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 430000
set_option maxRecDepth 4000

open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 coord advance)
open XuGap.MagneticSpin947 (Spin)
open XuGap.NativeFourier947 (stdChar_norm stdChar_star)
open scoped ComplexConjugate
variable {n t : ℕ} [NeZero n] [NeZero t]
open XuGap.ActualMagneticSignedPaths (Step opposite)
open XuGap.NativeFourierGradient947 (coordinateStep)

def chargeSite (b : Bool) (n : ℕ) [NeZero n] : Site n ≃ Box4 n where
  toFun x := ((ZMod.finEquiv n x.1,signedCoord b (ZMod.finEquiv n x.2.1)),
    (ZMod.finEquiv n x.2.2.1,signedCoord b (ZMod.finEquiv n x.2.2.2)))
  invFun y := ((ZMod.finEquiv n).symm y.1.1,(ZMod.finEquiv n).symm (signedCoord b y.1.2),
    (ZMod.finEquiv n).symm y.2.1,(ZMod.finEquiv n).symm (signedCoord b y.2.2))
  left_inv x := by simp [signed_twice]
  right_inv y := by simp [signed_twice]

def neutralSite (n : ℕ) [NeZero n] : Site n ≃ FlatSite n :=
  (chargeSite false n).trans (fromFlat false n).symm

theorem neutral_advance (i : Fin 4) (x : Site n) :
    neutralSite n (advance x i) = if i=2 then neutralSite n x - coordinateStep i
      else neutralSite n x + coordinateStep i := by
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [neutralSite,chargeSite,fromFlat,signedCoord,coordinateStep,advance,sub_eq_add_neg,add_comm]

theorem phase_turn (a x y : ZMod n) : phaseEdge a x (-y) = star (phaseEdge a x y) := by
  rw [phaseEdge,phaseEdge,stdChar_star,mul_neg]

theorem row_turn (x : ZMod n) : (rowPhase t x)⁻¹ = star (rowPhase t x) := by
  rw [rowPhase,stdChar_star,AddChar.map_neg_eq_inv]

theorem second_back (v : Layer n) (x y z w : ZMod n) :
    (secondEdge t n).symm v ((x,y),(z,w)) =
      rowPhase t x • v ((x,y-1),(z,w)) := by
  rw [secondEdge,weighted_back]
  have e : (Equiv.addRight ((0,1),(0,0))).symm ((x,y),(z,w)) = ((x,y-1),(z,w)) := by
    apply (Equiv.addRight ((0,1),(0,0))).injective
    rw [Equiv.apply_symm_apply,Equiv.coe_addRight]
    simp only [Prod.mk_add_mk,add_zero,sub_add_cancel]
  rw [e,←row_turn,inv_inv]

theorem fourth_back (v : Layer n) (x y z w : ZMod n) :
    (fourthEdge t n).symm v ((x,y),(z,w)) =
      star (rowPhase t z) • v ((x,y),(z,w-1)) := by
  rw [fourthEdge,weighted_back]
  have e : (Equiv.addRight ((0,0),(0,1))).symm ((x,y),(z,w)) = ((x,y),(z,w-1)) := by
    apply (Equiv.addRight ((0,0),(0,1))).injective
    rw [Equiv.apply_symm_apply,Equiv.coe_addRight]
    simp only [Prod.mk_add_mk,add_zero,sub_add_cancel]
  rw [e,row_turn]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.neutral_advance
#print axioms XuGap.MagneticGrid.phase_turn
#print axioms XuGap.MagneticGrid.row_turn
#print axioms XuGap.MagneticGrid.second_back
#print axioms XuGap.MagneticGrid.fourth_back
