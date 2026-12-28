import SeamMask
import BoxSteps

/-!
# Exact seam transition and transverse error at all grid points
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

def unitCoord (x : ZMod n) : ℝ := (x.val:ℝ)/n
def localWeight (a : ZMod n) (b : Bool) (x y : ZMod n) : ℂ :=
  seamMask b (unitCoord x) (ZMod.stdAddChar (a*y))

theorem unitCoord_mem (x : ZMod n) : 0 ≤ unitCoord x ∧ unitCoord x ≤ 1 :=
  ⟨by unfold unitCoord; positivity,
    div_le_one_of_le₀ (by exact_mod_cast x.val_lt.le) (by positivity)⟩

theorem local_bound (a : ZMod n) (b : Bool) (x y : ZMod n) :
    ‖localWeight a b x y‖ ≤ 1 :=
  mask_norm b (unitCoord_mem x).1 (unitCoord_mem x).2 (stdChar_norm _)

theorem local_floor (a x y : ZMod n) :
    3/4 ≤ ‖localWeight a false x y‖^2 + ‖localWeight a true x y‖^2 :=
  mask_floor (unitCoord_mem x).1 (unitCoord_mem x).2 (stdChar_norm _)

theorem local_end (x : ZMod n) :
    unitCoord (x+1) + (if x.val+1=n then (1:ℝ) else 0) =
      unitCoord x+(n:ℝ)⁻¹ := by
  have hn : (n:ℝ)≠0 := by exact_mod_cast NeZero.ne n
  have a := next_residue x
  unfold unitCoord
  split_ifs at * with h
  · have h' : ((x+1).val:ℝ) + n = (x.val:ℝ)+1 := by exact_mod_cast a
    field_simp only [hn]
    linear_combination (n:ℝ)^2 * h'
  · have h' : ((x+1).val:ℝ) = (x.val:ℝ)+1 := by
      rw [add_zero] at a
      exact_mod_cast a
    field_simp only [hn]
    linear_combination (n:ℝ)^2 * h'

theorem local_along (a : ZMod n) (b : Bool) (x y : ZMod n) :
    ‖localWeight a b x y * phaseEdge a x y - localWeight a b (x+1) y‖ ≤ 4*(n:ℝ)⁻¹ := by
  have e := local_end x
  rw [localWeight,localWeight,phaseEdge,jump]
  by_cases h : x.val+1=n
  · have z : unitCoord (x+1) = 0 := by
      have q := next_residue x
      rw [if_pos h,h] at q
      have f : (x+1).val=0 := by omega
      simp [unitCoord,f]
    rw [if_pos h,z] at e
    rw [if_pos h,z,mask_transition,←sub_mul,norm_mul,stdChar_norm,mul_one]
    refine (mask_along b (unitCoord_mem x).1 (unitCoord_mem x).2
      (by norm_num) le_rfl (stdChar_norm _)).trans_eq ?_
    rw [abs_of_nonpos (by linarith [(unitCoord_mem x).2] : unitCoord x - 1 ≤ 0)]
    linarith
  · rw [if_neg h,add_zero] at e
    rw [if_neg h,zero_mul,map_zero_eq_one,mul_one]
    refine (mask_along b (unitCoord_mem x).1 (unitCoord_mem x).2
      (unitCoord_mem _).1 (unitCoord_mem _).2 (stdChar_norm _)).trans_eq ?_
    rw [e,show unitCoord x - (unitCoord x + (n:ℝ)⁻¹) = -(n:ℝ)⁻¹ by ring,abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹)]

theorem local_across (a : ZMod n) (b : Bool) (x y : ZMod n) :
    ‖localWeight a b x y - localWeight a b x (y+1)‖ ≤ ‖ZMod.stdAddChar a - 1‖ := by
  rw [localWeight,localWeight]
  refine (mask_across b (unitCoord_mem x).1 (unitCoord_mem x).2).trans_eq ?_
  rw [mul_add,mul_one,map_add_eq_mul,norm_sub_rev,←mul_sub_one,norm_mul,stdChar_norm,one_mul]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.unitCoord_mem
#print axioms XuGap.MagneticGrid.local_bound
#print axioms XuGap.MagneticGrid.local_floor
#print axioms XuGap.MagneticGrid.local_end
#print axioms XuGap.MagneticGrid.local_along
#print axioms XuGap.MagneticGrid.local_across
