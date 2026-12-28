import AxisPhases
import ColorSites
import ColorTransport
import ChargedBox

/-!
# The literal adjoint links implement both charged boxes and the neutral flat array
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 510000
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
variable (h : n=1*n) (g : n=2*t)

theorem neutral_match (n : ℕ) [NeZero n] :
    stepsMatch (seam (reference 0 n)) (neutralSite n) neutral (flatSteps n) := by
  intro i v x
  rw [seam_diagonal,neutral_line,one_smul,neutral_advance]
  by_cases e : i=2
  · rw [if_pos e]
    subst i
    simp [turnStep,opposite,moveOne,flat_back]
  · rw [if_neg e]
    simp [turnStep,moveOne,e,flat_apply]

theorem upper_match :
    stepsMatch (seam (reference 0 n)) (chargeSite false n) upper
      (oriented false (boxSteps h g)) := by
  intro i v x
  rw [seam_diagonal,upper_line]
  apply congrArg (tint upper)
  fin_cases i
  · change phaseTwice (seamAngle x 0) • v (chargeSite false n (advance x 0)) = firstEdge ((1:ℕ):ZMod n) v (chargeSite false n x)
    rw [phase_first]
    simp [chargeSite,advance,signedCoord,firstEdge_apply]
    congr 1
    apply congrArg (asSite v)
    simp [sub_eq_add_neg,add_comm]
  · change phaseTwice (seamAngle x 1) • v (chargeSite false n (advance x 1)) = secondEdge n n v (chargeSite false n x)
    rw [phase_second]
    simp [chargeSite,advance,signedCoord,secondEdge_apply]
    congr 1
    apply congrArg (asSite v)
    simp [sub_eq_add_neg,add_comm]
  · change phaseTwice (seamAngle x 2) • v (chargeSite false n (advance x 2)) = thirdEdge (-((2:ℕ):ZMod n)) v (chargeSite false n x)
    rw [phase_third]
    simp [chargeSite,advance,signedCoord,thirdEdge_apply]
    congr 1
    apply congrArg (asSite v)
    simp [sub_eq_add_neg,add_comm]
  · change phaseTwice (seamAngle x 3) • v (chargeSite false n (advance x 3)) = fourthEdge t n v (chargeSite false n x)
    rw [phase_fourth x g]
    simp [chargeSite,advance,signedCoord,fourthEdge_apply]
    congr 1
    apply congrArg (asSite v)
    simp [sub_eq_add_neg,add_comm]

theorem lower_match :
    stepsMatch (seam (reference 0 n)) (chargeSite true n) lowerColor
      (oriented true (boxSteps h g)) := by
  intro i v x
  rw [seam_diagonal,lower_line]
  apply congrArg (tint lowerColor)
  change star (phaseTwice (seamAngle x i)) • _ = _
  fin_cases i
  · change star (phaseTwice (seamAngle x 0)) • v (chargeSite true n (advance x 0)) = firstEdge ((1:ℕ):ZMod n) v (chargeSite true n x)
    rw [phase_first]
    simp [chargeSite,advance,signedCoord,firstEdge_apply,phase_turn]
    congr 1
    apply congrArg (asSite v)
    simp [sub_eq_add_neg,add_comm]
  · change star (phaseTwice (seamAngle x 1)) • v (chargeSite true n (advance x 1)) = (secondEdge n n).symm v (chargeSite true n x)
    rw [phase_second,star_star]
    simp [chargeSite,advance,signedCoord,second_back,sub_eq_add_neg,add_comm]
    congr 1
    apply congrArg (asSite v)
    simp [sub_eq_add_neg,add_comm]
  · change star (phaseTwice (seamAngle x 2)) • v (chargeSite true n (advance x 2)) = thirdEdge (-((2:ℕ):ZMod n)) v (chargeSite true n x)
    rw [phase_third]
    simp [chargeSite,advance,signedCoord,thirdEdge_apply,phase_turn]
    congr 1
    apply congrArg (asSite v)
    simp [sub_eq_add_neg,add_comm]
  · change star (phaseTwice (seamAngle x 3)) • v (chargeSite true n (advance x 3)) = (fourthEdge t n).symm v (chargeSite true n x)
    rw [phase_fourth x g]
    simp [chargeSite,advance,signedCoord,fourth_back,sub_eq_add_neg,add_comm]
    congr 1
    apply congrArg (asSite v)
    simp [sub_eq_add_neg,add_comm]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.neutral_match
#print axioms XuGap.MagneticGrid.upper_match
#print axioms XuGap.MagneticGrid.lower_match
