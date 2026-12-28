import LocalizedWord

/-!
# Counting-norm comparison for four weighted fields
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Module Finset
open XuGap.MagneticSpin947 (Spin gamma)
open XuGap.MagneticGammaHermitian947 (gammaLI)
open XuGap.ActualMagneticSignedPaths (Step stepVector opposite)
open XuGap.ActualMagneticPathTransport (displacement)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativeBandKernel (KOp KOp_weighted_summable KOp_weighted_uniform)
open XuGap.ActualNativeBandOperatorMoments (KOp_summable)
open XuGap.ActualNativeGlobalBand (globalWidth globalWidth_pos)
variable {α β : Type} [Fintype α] [Fintype β]
  {T : Directions (Section α)} {v : Section α} {b : ℝ}
variable {S : Directions (Section β)} {R : Section α →ₗ[ℂ] Section β}

def weigh (w : α → ℂ) : Section α →ₗ[ℂ] Section α where
  toFun v := asSite.symm fun x => w x • v x
  map_add' u v := by
    apply PiLp.ext
    intro x
    exact smul_add (w x) (u x) (v x)
  map_smul' c v := by
    apply PiLp.ext
    intro x
    exact smul_comm (w x) c (v x)

theorem weigh_point (w : α → ℂ) (u : Section α) (x : α) :
    weigh w u x = w x • u x := rfl

theorem weigh_spin (w : α → ℂ) : spinLinear (weigh w) := by
  intro f u
  apply PiLp.ext
  intro x
  rw [weigh_point,spinOp_apply,spinOp_apply,weigh_point,map_smul]

theorem weigh_norm (w : α → ℂ) (a : ∀ i, ‖w i‖ ≤ 1) (u : Section α) :
    ‖weigh w u‖ ≤ ‖u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  apply sum_le_sum
  intro i _
  rw [weigh_point,norm_smul]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (a i)) 2

def unweighted (p : Equiv.Perm α) : UnitaryStep (Section α) :=
  weightedStep p (fun _ => 1) (fun _ => norm_one)

theorem zero_phase (p : Equiv.Perm α) (u : Section α) (x : α) :
    unweighted p u x = u (p x) := one_smul ℂ _

theorem weigh_price (p : Equiv.Perm α) (w z : α → ℂ) (hz : ∀ i, ‖z i‖=1)
    (hb : 0 ≤ b) (a : ∀ x, ‖w x * z x - w (p x)‖ ≤ b) :
    movePrice (weigh w) (weightedStep p z hz) (unweighted p) b := by
  intro u
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,PiLp.norm_sq_eq_of_L2,
    ←Equiv.sum_comp p (fun x => ‖u x‖^2),mul_sum]
  apply sum_le_sum
  intro i _
  rw [PiLp.sub_apply,weigh_point,weighted_apply,zero_phase,weigh_point,smul_smul,←sub_smul,
    norm_smul,←mul_pow]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (a i) (norm_nonneg _)) 2

theorem weigh_collect (w : Bool → Bool → α → ℂ)
    (lower : ∀ x, 1/4 ≤ ∑ i, ∑ j, ‖w i j x‖^2)
    (u : Section α) (c : ℝ) (hc : 0 ≤ c) (a : ∀ i j, ‖weigh (w i j) u‖ ≤ c) :
    ‖u‖ ≤ 4*c := by
  have single (i j : Bool) : ‖weigh (w i j) u‖^2 = ∑ x, ‖w i j x‖^2*‖u x‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [weigh_point,norm_smul,mul_pow]
  have b : 1/4*‖u‖^2 ≤ ∑ i, ∑ j, ‖weigh (w i j) u‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,mul_sum]
    simp only [single]
    conv_rhs =>
      enter [2,i]
      rw [sum_comm]
    rw [sum_comm]
    apply sum_le_sum
    intro x _
    simp only [←sum_mul]
    exact mul_le_mul_of_nonneg_right (lower x) (sq_nonneg _)
  have r := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ)
    (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (a i j) 2))
  simp only [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat] at r
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [b,r]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.weigh_point
#print axioms XuGap.MagneticGrid.weigh_spin
#print axioms XuGap.MagneticGrid.weigh_norm
#print axioms XuGap.MagneticGrid.zero_phase
#print axioms XuGap.MagneticGrid.weigh_price
#print axioms XuGap.MagneticGrid.weigh_collect
