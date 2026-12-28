import TwistLift

/-!
# Half of the doubled orbit forces a signed difference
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

def runSteps {m : ℕ} [NeZero m] (i : Fin 4) (u : FlatGrid m) : ℕ → FlatGrid m
  | 0 => u
  | l+1 => flatSteps m i (runSteps i u l)

theorem run_at (i : Fin 4) (u : FlatGrid n) (k : ℕ) (y : FlatSite n) :
    runSteps i u k y = u (y+k • coordinateStep i) := by
  induction k generalizing y with
  | zero => rw [runSteps,zero_smul,add_zero]
  | succ k ih =>
    rw [runSteps,flat_apply,ih,succ_nsmul,add_assoc,add_comm (coordinateStep i)]

theorem run_delta (i : Fin 4) (u : FlatGrid n) (k : ℕ) :
    ‖runSteps i u k - u‖ ≤ k*‖delta (flatSteps n i) u‖ := by
  induction k with
  | zero => simp [runSteps]
  | succ k ih =>
    rw [runSteps,Nat.cast_succ,add_mul,one_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (flatSteps n i u) _).trans ?_
    rw [←map_sub,LinearIsometryEquiv.norm_map]
    exact add_le_add ih le_rfl

theorem half_run (j : Fin 3) (u : FlatGrid n) :
    runSteps (if j=0 then 1 else 0) (twistLift n j u) n = -twistLift n j u := by
  have a : n • (coordinateStep (if j=0 then 1 else 0) : FlatSite (2*n)) = halfMove n j := by
    funext i
    rw [Pi.smul_apply,coordinateStep,halfMove]
    split <;> simp
  apply PiLp.ext
  intro y
  rw [run_at,a,PiLp.neg_apply,twist_at,twist_at,cover_half,sheet_half,neg_smul]

theorem twist_floor (j : Fin 3) (u : FlatGrid n) (k : ℕ) :
    2*‖u‖ ≤ n*freeCost*‖fullWord (twistSteps j n) k u‖ := by
  let i : Fin 4 := if j=0 then 1 else 0
  have a := (run_delta i (twistLift n j u) n).trans
    (mul_le_mul_of_nonneg_left (free_gradient k _ _) (Nat.cast_nonneg _))
  rw [half_run,neg_sub_left, norm_neg,← two_smul ℝ,norm_smul,Real.norm_ofNat,
    ← twist_word,twist_norm,twist_norm] at a
  linarith only [a]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.run_at
#print axioms XuGap.MagneticGrid.run_delta
#print axioms XuGap.MagneticGrid.half_run
#print axioms XuGap.MagneticGrid.twist_floor
