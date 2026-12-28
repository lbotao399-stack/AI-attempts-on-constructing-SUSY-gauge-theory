import TwistPhase

/-!
# The lifted spinor and all path windings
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

def twistLift (n : ℕ) [NeZero n] (j : Fin 3) : FlatGrid n →ₗ[ℂ] FlatGrid (2*n) where
  toFun u := asSite.symm fun y => sheet j y • u (coverCell n y).1
  map_add' u v := by
    apply PiLp.ext
    intro y
    exact smul_add (sheet j y) (u (coverCell n y).1) (v (coverCell n y).1)
  map_smul' c u := by
    apply PiLp.ext
    intro y
    exact smul_comm (sheet j y) c (u (coverCell n y).1)

theorem twist_at (j : Fin 3) (u : FlatGrid n) (y : FlatSite (2*n)) :
    twistLift n j u y = sheet j y • u (coverCell n y).1 := rfl

theorem twist_norm (j : Fin 3) (u : FlatGrid n) : ‖twistLift n j u‖ = 4*‖u‖ := by
  have a : ‖twistLift n j u‖^2 = (4*‖u‖)^2 := by
    rw [section_sq,mul_pow,section_sq]
    simp only [twist_at,norm_smul,sheet_unit,one_mul]
    norm_num
    exact cover_sum (fun x => ‖u x‖^2)
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp a

def twistSteps (j : Fin 3) (n : ℕ) [NeZero n] : Directions (FlatGrid n) :=
  fun i => weightedStep (Equiv.addRight (coordinateStep i)) (seamValue j i) (seam_unit j i)

theorem twist_spin (j : Fin 3) : spinLinear (twistLift n j) := by
  intro f u
  apply PiLp.ext
  intro y
  rw [twist_at,spinOp_apply,spinOp_apply,twist_at,map_smul]

theorem twist_steps (j : Fin 3) :
    stepPrice (twistLift n j) (twistSteps j n) (flatSteps (2*n)) 0 := by
  intro i u
  have a : twistLift n j (twistSteps j n i u) = flatSteps (2*n) i (twistLift n j u) := by
    apply PiLp.ext
    intro y
    rw [flat_apply,twist_at,twist_at,twistSteps,weighted_apply,Equiv.coe_addRight,smul_smul,
      cell_step,sheet_step]
  rw [a,sub_self,norm_zero,zero_mul]

theorem twist_word (j : Fin 3) (k : ℕ) (u : FlatGrid n) :
    twistLift n j (fullWord (twistSteps j n) k u) =
      fullWord (flatSteps (2*n)) k (twistLift n j u) :=
  transfer_exact (twist_steps j) (twist_spin j) k u

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.twist_at
#print axioms XuGap.MagneticGrid.twist_norm
#print axioms XuGap.MagneticGrid.twist_spin
#print axioms XuGap.MagneticGrid.twist_steps
#print axioms XuGap.MagneticGrid.twist_word
