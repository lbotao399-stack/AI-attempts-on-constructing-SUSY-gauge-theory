import FlatSteps
import LevelPhase

/-!
# The neutral spin and second-difference symbols in the centered convention
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

open Finset
open XuGap.NativeFourier947 XuGap.NativeFourierParseval947 XuGap.NativeFourierGradient947
open XuGap.NativeSmoothBandGradient947
open XuGap.MagneticSpin947 (Spin gamma)
open XuGap.MagneticGammaHermitian947 (gammaLI gammaCLM)
open XuGap.NativeSmoothBandSpin947
variable {n : ℕ} [NeZero n]

open Complex

theorem char_sine (j : ZMod n) :
    (1/2:ℂ) * (ZMod.stdAddChar j - star (ZMod.stdAddChar j)) =
      I * (Real.sin (angle j):ℂ) := by
  have h := turn_sine j
  rw [turn_character,←stdChar_star] at h
  have e : (star (ZMod.stdAddChar j))⁻¹ = ZMod.stdAddChar j := by
    have a : ZMod.stdAddChar j * star (ZMod.stdAddChar j) = 1 := by
      rw [stdChar_star,←AddChar.map_add_eq_mul,add_neg_cancel,AddChar.map_zero_eq_one]
    exact (eq_inv_of_mul_eq_one_left a).symm
  rw [e] at h
  linear_combination -h

theorem char_cosine (j : ZMod n) :
    ZMod.stdAddChar j - 2 + star (ZMod.stdAddChar j) = -(diagonal j:ℂ) := by
  have h := turn_cosine j
  rw [turn_character,←stdChar_star] at h
  have e : (star (ZMod.stdAddChar j))⁻¹ = ZMod.stdAddChar j := by
    have a : ZMod.stdAddChar j * star (ZMod.stdAddChar j) = 1 := by
      rw [stdChar_star,←AddChar.map_add_eq_mul,add_neg_cancel,AddChar.map_zero_eq_one]
    exact (eq_inv_of_mul_eq_one_left a).symm
  rw [e] at h
  linear_combination h

theorem mode_center (k : FlatSite n) (i : Fin 4) (u : FlatGrid n) :
    mode k (meanDelta (flatSteps n i) u) =
      (I*(Real.sin (angle (k i)):ℂ)) • mode k u := by
  rw [meanDelta,map_smul,map_sub,mode_step,mode_back,←sub_smul,smul_smul,char_sine]

theorem mode_lap (k : FlatSite n) (i : Fin 4) (u : FlatGrid n) :
    mode k (laplace (flatSteps n i) u) = (-(diagonal (k i):ℂ)) • mode k u := by
  rw [laplace,map_add,map_sub,map_smul,mode_step,mode_back,←sub_smul,←add_smul,char_cosine]

theorem mode_slash (k : FlatSite n) (u : FlatGrid n) :
    mode k (discreteSlash (flatSteps n) u) =
      I • realSlash (fun i => Real.sin (angle (k i))) (mode k u) := by
  rw [discreteSlash,map_sum,realSlash_apply,smul_sum]
  apply sum_congr rfl
  intro i _
  rw [mode_spin,mode_center,map_smul,smul_smul]
  rfl

theorem real_slash_norm (p : Fin 4 → ℝ) (v : Spin) :
    ‖I • realSlash p v‖^2 = (∑ i,(p i)^2)*‖v‖^2 := by
  have h : ⟪realSlash p v,realSlash p v⟫_ℂ = ((∑ i,(p i)^2:ℝ):ℂ)*⟪v,v⟫_ℂ := by
    rw [realSlash_hermitian,realSlash_square,inner_smul_right]
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
  rw [norm_smul,norm_I,one_mul]
  apply Complex.ofReal_injective
  push_cast at h ⊢
  exact h

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.char_sine
#print axioms XuGap.MagneticGrid.char_cosine
#print axioms XuGap.MagneticGrid.mode_center
#print axioms XuGap.MagneticGrid.mode_lap
#print axioms XuGap.MagneticGrid.mode_slash
#print axioms XuGap.MagneticGrid.real_slash_norm
