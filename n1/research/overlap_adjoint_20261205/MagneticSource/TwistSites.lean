import TwistColor

/-!
# Color by color identification at the three physical seams
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

open Finset
open XuGap.ActualFiniteSU2OverlapU01 (Config Site coord advance SU2 fundamental colorBasis)
open XuGap.MagneticSpin947 (Spin)
open XuGap.NativeFourierGradient947 (coordinateStep)
open XuGap.ActualMagneticSignedPaths (opposite)
variable {n : ℕ} [NeZero n]
open Matrix
open XuGap.NativePTransitions947
variable {j : Fin 3}

theorem twist_cross (x : Site n) (i : Fin 4) (j : Fin 3) :
    (if (coord x i).val+1=n then crossSign j i else 1) =
      seamValue j i (neutralSite n x) := by
  fin_cases i <;>
    simp [coord,crossSign,seamValue,neutralSite,chargeSite,fromFlat,signedCoord,fin_val]

theorem twist_match (n : ℕ) [NeZero n] (j : Fin 3) :
    stepsMatch (seam 1) (neutralSite n) (realAxis j) (twistSteps j n) := by
  intro i v x
  rw [axis_spin,twist_cross,neutral_advance]
  by_cases e : i=2
  · rw [if_pos e]
    subst i
    have a : twistSteps j n 2 = flatSteps n 2 := by
      ext w y : 2
      simp [twistSteps,weighted_apply,seamValue,crossSign,flat_apply]
    simp [turnStep,opposite,moveOne,a,seamValue,crossSign,flat_back]
  · rw [if_neg e]
    simp [turnStep,moveOne,e,twistSteps,weighted_apply]

def axisPack (u : Fin 3 → FlatGrid n) : Fields n :=
  ∑ j, paint (neutralSite n) (realAxis j) (u j)

theorem axis_value (u : Fin 3 → FlatGrid n) (x : Site n) (j : Fin 3) :
    axisPack u x j = toSpin (u j (neutralSite n x)) := by
  fin_cases j <;>
    simp [axisPack,Fin.sum_univ_three,paint_at,tint_eval,realAxis,Pi.single_apply]

theorem axis_full (f : Fields n) : ∃ u, axisPack u = f := by
  refine ⟨fun j => asSite.symm fun y => fromSpin (f ((neutralSite n).symm y) j),?_⟩
  apply PiLp.ext
  intro x
  apply PiLp.ext
  intro j
  rw [axis_value]
  change toSpin (fromSpin (f ((neutralSite n).symm (neutralSite n x)) j)) = _
  rw [Equiv.symm_apply_apply,spin_cancel]

theorem axis_norm (u : Fin 3 → FlatGrid n) : ‖axisPack u‖^2 = ∑ j, ‖u j‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp_rw [show ∀ x, ‖axisPack u x‖^2 = ∑ j, ‖axisPack u x j‖^2 from
    fun x => PiLp.norm_sq_eq_of_L2 _ _,axis_value,LinearIsometry.norm_map]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [section_sq,Equiv.sum_comp (neutralSite n) (fun x => ‖u j x‖^2)]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.twist_cross
#print axioms XuGap.MagneticGrid.twist_match
#print axioms XuGap.MagneticGrid.axis_value
#print axioms XuGap.MagneticGrid.axis_full
#print axioms XuGap.MagneticGrid.axis_norm
