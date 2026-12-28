import ChainLine

/-!
# The single removed row per magnetic orbit
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Module Submodule Finset
variable {ι : Type} [Fintype ι] {L : ℕ} [NeZero L]

structure Orbit (ι : Type) (L : ℕ) where
  forward : Equiv.Perm ι
  level : ι → ZMod L
  step : ∀ i, level (forward i) = level i + 1

variable (p : Orbit ι L)

def speed (L : ℕ) : ℝ := 2*Real.pi / L
def rates (i : ι) := ratio (angle (p.level i))

def boundary (p : Orbit ι L) := {i : ι // p.level i = lastIndex L}

instance : Fintype (boundary p) := inferInstanceAs (Fintype {i : ι // p.level i = lastIndex L})

def lastRow : Line ι →ₗ[ℂ] (boundary p → ℂ) where
  toFun v j := v j.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def backRows := (shiftBack p.forward (rates p)).comp (LinearMap.ker (lastRow p)).subtype

def chainSpace : Submodule ℂ (Line ι) := (LinearMap.range (backRows p))ᗮ

def boundaryLoss (v : Line ι) : ℝ :=
  ∑ i, if p.level i = lastIndex L then 2*‖v i‖^2 else 0

theorem speed_positive (L : ℕ) [NeZero L] : 0 < speed L := by
  exact div_pos (mul_pos (by norm_num) Real.pi_pos) (by exact_mod_cast NeZero.pos L)

theorem back_estimate (h : speed L ≤ 1/16) (v : Line ι) :
    speed L * ‖v‖^2 ≤ ‖shiftBack p.forward (rates p) v‖^2 + boundaryLoss p v := by
  refine le_trans ?_ (add_le_add (back_square p.forward (rates p)
    (fun i => ratio_pos _) v) le_rfl)
  rw [PiLp.norm_sq_eq_of_L2,Finset.mul_sum,boundaryLoss,←Finset.sum_add_distrib]
  apply sum_le_sum
  intro i _
  split_ifs with hi
  · have e : speed L ≤ 1 + rates p i ^ 2 - rates p i - rates p (p.forward i) + 2 := by
      have s : rates p (p.forward i) ≤ 3/2 := ratio_le _
      nlinarith only [s,h,sq_nonneg (rates p i-1/2)]
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right e (sq_nonneg _)
  · rw [add_zero,rates,rates,p.step,next_angle hi]
    exact mul_le_mul_of_nonneg_right (ratio_floor (speed_positive L).le h _) (sq_nonneg _)

theorem back_lower (h : speed L ≤ 1/16) (v : LinearMap.ker (lastRow p)) :
    Real.sqrt (speed L) * ‖v‖ ≤ ‖backRows p v‖ := by
  have a : boundaryLoss p v = 0 := by
    apply sum_eq_zero
    intro i _
    split_ifs with hi
    · have e : (v:Line ι) i = 0 :=
        congrFun (LinearMap.mem_ker.mp v.property) (⟨i,hi⟩ : boundary p)
      rw [e,norm_zero]; ring
    · rfl
  have t := back_estimate p h v
  rw [a,add_zero] at t
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,Real.sq_sqrt (speed_positive L).le]
  exact t

theorem chain_dim (h : speed L ≤ 1/16) :
    finrank ℂ (chainSpace p) ≤ Fintype.card (boundary p) := by
  have inj : Function.Injective (backRows p) := by
    rw [←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro v he
    have a := back_lower p h v
    rw [he,norm_zero] at a
    exact norm_le_zero_iff.mp
      (nonpos_of_mul_nonpos_right a (Real.sqrt_pos.mpr (speed_positive L)))
  have q := (LinearMap.range (backRows p)).finrank_add_finrank_orthogonal
  rw [LinearMap.finrank_range_of_inj inj] at q
  have u := (lastRow p).finrank_range_add_finrank_ker
  have b := (LinearMap.range (lastRow p)).finrank_le
  rw [Module.finrank_pi] at b
  unfold chainSpace
  omega

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.speed_positive
#print axioms XuGap.MagneticGrid.back_estimate
#print axioms XuGap.MagneticGrid.back_lower
#print axioms XuGap.MagneticGrid.chain_dim
