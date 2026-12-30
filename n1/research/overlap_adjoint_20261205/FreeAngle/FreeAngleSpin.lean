import FreeAngleAlias

/-!
# The physical plus projection and the two complementary native bands
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix InnerProductSpace
open XuGap.MagneticSpin947
open XuGap.ActualNativeQColor (SOp)
open XuGap.NativeSmoothBandRealDenom947
open XuGap.NativeActualSmoothBand947
open XuGap.NativeSmoothBandAlias947 XuGap.NativeSmoothBandAliasSum947
open XuGap.NativeSmoothBandVector947 XuGap.NativeSmoothBandSpin947
open XuGap.ActualNativeBandInvolution XuGap.ActualNativeBandSignHaar
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 150000

def negativePart (Q : SOp) : SOp := (1/2:ℂ) • (1-Q)

theorem negativePart_apply (Q : SOp) (v : Spin) :
    negativePart Q v = (1/2:ℂ) • (v-Q v) := rfl

theorem neg_pos_add (Q : SOp) (v : Spin) :
    negativePart Q v + negativePart (-Q) v = v := by
  simp only [negativePart_apply,ContinuousLinearMap.neg_apply]
  module

theorem negativePart_fixed (Q : SOp) (v : Spin) :
    negativePart Q v = v ↔ Q v = -v := by
  rw [negativePart_apply]
  constructor
  · intro h
    have he := congrArg ((2:ℂ) • ·) h
    dsimp only at he
    rw [smul_smul,show (2:ℂ)*(1/2)=1 by norm_num,one_smul,two_smul] at he
    exact neg_injective (by rw [neg_neg]; exact add_left_cancel (by simpa only [sub_eq_add_neg] using he :
      v + -Q v = v + v))
  · intro h
    rw [h]
    module

theorem negativePart_idem (Q : SOp) (h : ∀ v, Q (Q v)=v) (v : Spin) :
    negativePart Q (negativePart Q v) = negativePart Q v := by
  rw [negativePart_fixed,negativePart_apply,map_smul,map_sub,h,←smul_neg,neg_sub]

theorem negativePart_bound (Q : SOp) (h : ∀ v, ‖Q v‖ = ‖v‖) (v : Spin) :
    ‖negativePart Q v‖ ≤ ‖v‖ := by
  rw [negativePart_apply,norm_smul]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)).trans_eq ?_
  rw [h,norm_div,norm_one,show ‖(2:ℂ)‖ = 2 by norm_num]
  ring

theorem sign_norm (k : ℕ) (p : Momentum) (v : Spin) : ‖realBandSign k p v‖ = ‖v‖ := by
  have h := realBandSign_hermitian k p v (realBandSign k p v)
  rw [show realBandSign k p (realBandSign k p v)=v from
    DFunLike.congr_fun (realBandSign_square k p) v] at h
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
  have he : ‖realBandSign k p v‖^2 = ‖v‖^2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

def posSpin := negativePart gamma5
def negSpin := negativePart (-gamma5)
def filled (k : ℕ) (p : Momentum) := negativePart (realBandSign k p)
def vacant (k : ℕ) (p : Momentum) := negativePart (-realBandSign k p)

theorem pos_entry (v : Spin) (μ : Fin 4) : posSpin v μ = if finePlus μ then v μ else 0 := by
  rw [posSpin,negativePart_apply,PiLp.smul_apply,PiLp.sub_apply,gamma5_entry,smul_eq_mul]
  by_cases h : μ=0 ∨ μ=3 <;> simp [chiralitySign,finePlus,h]
  ring

theorem neg_entry (v : Spin) (μ : Fin 4) : negSpin v μ = if !finePlus μ then v μ else 0 := by
  rw [negSpin,negativePart_apply,PiLp.smul_apply,PiLp.sub_apply,
    ContinuousLinearMap.neg_apply,PiLp.neg_apply,gamma5_entry,smul_eq_mul]
  by_cases h : μ=0 ∨ μ=3 <;> simp [chiralitySign,finePlus,h]
  ring

theorem pos_neg (v : Spin) : posSpin v + negSpin v = v := neg_pos_add _ _
theorem pos_idem (v : Spin) : posSpin (posSpin v) = posSpin v := negativePart_idem _ gamma5_square _
theorem neg_idem (v : Spin) : negSpin (negSpin v) = negSpin v :=
  negativePart_idem _ (fun z => by simp only [ContinuousLinearMap.neg_apply,map_neg,neg_neg,gamma5_square]) _

theorem pos_neg_zero (v : Spin) : posSpin (negSpin v) = 0 := by
  exact add_right_cancel (by rw [pos_neg,zero_add,neg_idem] : posSpin (negSpin v) + negSpin (negSpin v) =
    0 + negSpin (negSpin v))

theorem neg_pos_zero (v : Spin) : negSpin (posSpin v) = 0 := by
  have h := pos_neg (posSpin v)
  rw [pos_idem,add_eq_left] at h
  exact h

theorem pos_bound (v : Spin) : ‖posSpin v‖ ≤ ‖v‖ := negativePart_bound _ gamma5_norm _
theorem neg_bound (v : Spin) : ‖negSpin v‖ ≤ ‖v‖ :=
  negativePart_bound _ (fun z => by rw [ContinuousLinearMap.neg_apply,norm_neg,gamma5_norm]) _

theorem filled_vacant (k : ℕ) (p : Momentum) (v : Spin) :
    filled k p v + vacant k p v = v := neg_pos_add _ _

theorem filled_idem (k : ℕ) (p : Momentum) (v : Spin) :
    filled k p (filled k p v) = filled k p v :=
  negativePart_idem _ (fun z => DFunLike.congr_fun (realBandSign_square k p) z) _

theorem vacant_idem (k : ℕ) (p : Momentum) (v : Spin) :
    vacant k p (vacant k p v) = vacant k p v := by
  apply negativePart_idem
  intro z
  rw [ContinuousLinearMap.neg_apply,ContinuousLinearMap.neg_apply,map_neg,neg_neg]
  exact DFunLike.congr_fun (realBandSign_square k p) z

theorem vacant_filled (k : ℕ) (p : Momentum) (v : Spin) :
    vacant k p (filled k p v)=0 := by
  have h := filled_vacant k p (filled k p v)
  rw [filled_idem,add_eq_left] at h
  exact h

theorem vacant_bound (k : ℕ) (p : Momentum) (v : Spin) : ‖vacant k p v‖ ≤ ‖v‖ :=
  negativePart_bound _ (fun z => by rw [ContinuousLinearMap.neg_apply,norm_neg,sign_norm]) _

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.negativePart
#print axioms XuGap.MagneticGrid.SignedCell.negativePart_apply
#print axioms XuGap.MagneticGrid.SignedCell.neg_pos_add
#print axioms XuGap.MagneticGrid.SignedCell.negativePart_fixed
#print axioms XuGap.MagneticGrid.SignedCell.negativePart_idem
#print axioms XuGap.MagneticGrid.SignedCell.negativePart_bound
#print axioms XuGap.MagneticGrid.SignedCell.sign_norm
#print axioms XuGap.MagneticGrid.SignedCell.posSpin
#print axioms XuGap.MagneticGrid.SignedCell.negSpin
#print axioms XuGap.MagneticGrid.SignedCell.filled
#print axioms XuGap.MagneticGrid.SignedCell.vacant
#print axioms XuGap.MagneticGrid.SignedCell.pos_entry
#print axioms XuGap.MagneticGrid.SignedCell.neg_entry
#print axioms XuGap.MagneticGrid.SignedCell.pos_neg
#print axioms XuGap.MagneticGrid.SignedCell.pos_idem
#print axioms XuGap.MagneticGrid.SignedCell.neg_idem
#print axioms XuGap.MagneticGrid.SignedCell.pos_neg_zero
#print axioms XuGap.MagneticGrid.SignedCell.neg_pos_zero
#print axioms XuGap.MagneticGrid.SignedCell.pos_bound
#print axioms XuGap.MagneticGrid.SignedCell.neg_bound
#print axioms XuGap.MagneticGrid.SignedCell.filled_vacant
#print axioms XuGap.MagneticGrid.SignedCell.filled_idem
#print axioms XuGap.MagneticGrid.SignedCell.vacant_idem
#print axioms XuGap.MagneticGrid.SignedCell.vacant_filled
#print axioms XuGap.MagneticGrid.SignedCell.vacant_bound

/-!
# The occupied subspace as a graph and the exact principal fiber at zero
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix InnerProductSpace
open XuGap.MagneticSpin947
open XuGap.ActualNativeQColor (SOp)
open XuGap.NativeSmoothBandRealDenom947
open XuGap.NativeActualSmoothBand947
open XuGap.NativeSmoothBandAlias947 XuGap.NativeSmoothBandAliasSum947
open XuGap.NativeSmoothBandVector947 XuGap.NativeSmoothBandSpin947
open XuGap.ActualNativeBandInvolution XuGap.ActualNativeBandSignHaar
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 150000

def slope (r : Momentum) : SOp := (-Complex.I) • realSlash r

theorem slope_swaps (r : Momentum) (v : Spin) :
    posSpin (slope r v) = slope r (negSpin v) := by
  rw [posSpin,negSpin,negativePart_apply,negativePart_apply,slope,
    ContinuousLinearMap.neg_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply,map_smul,map_smul,gamma5_slash_anti,map_sub,map_neg]
  module

theorem slope_plus (r : Momentum) (v : Spin) :
    posSpin (slope r (posSpin v)) = 0 := by
  rw [slope_swaps,neg_pos_zero,map_zero]

theorem slope_square (r : Momentum) (v : Spin) :
    slope r (slope r v) = -(realGraphSize r:ℂ) • v := by
  rw [slope,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,map_smul,
    realSlash_square,smul_smul,smul_smul,neg_mul_neg,←sq,Complex.I_sq,neg_one_mul]
  rfl

theorem overlap_expression (r : Momentum) (v : Spin) :
    graphOverlap r v = (graphEnergy r:ℂ) • (v-slope r v) := by
  rw [graphOverlap,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,slope,ContinuousLinearMap.smul_apply]
  module

theorem slope_inverse (r : Momentum) (v : Spin) :
    (graphEnergy r:ℂ) • (v-slope r (slope r v))=v := by
  have hn : 0 ≤ realGraphSize r := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have he : (graphEnergy r:ℂ)*(1+(realGraphSize r:ℂ))=1 := by
    have h : 1 + (realGraphSize r:ℂ) ≠ 0 := by
      exact_mod_cast (show 1+realGraphSize r ≠ 0 by linarith)
    rw [graphEnergy,Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_one,inv_mul_cancel₀ h]
  rw [slope_square,neg_smul,sub_neg_eq_add,show v+(realGraphSize r:ℂ) • v =
    (1+(realGraphSize r:ℂ)) • v by rw [add_smul,one_smul],smul_smul,he,one_smul]

theorem overlap_graph (r : Momentum) (v w : Spin) :
    graphOverlap r v = w ↔ v = w + slope r w := by
  constructor
  · intro h
    rw [←h,overlap_expression,map_smul,map_sub,←smul_add,
      show v-slope r v+(slope r v-slope r (slope r v)) = v-slope r (slope r v) by abel,
      slope_inverse]
  · intro h
    rw [h,overlap_expression,map_add,
      show w+slope r w-(slope r w+slope r (slope r w)) = w-slope r (slope r w) by abel,
      slope_inverse]

theorem filled_test (k : ℕ) (p : Momentum) (v : Spin) :
    filled k p v = v ↔ smoothBandOperator k p v = posSpin v := by
  rw [filled,negativePart_fixed,realBandSign,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
    posSpin,negativePart_apply]
  constructor
  · intro h
    have hx := congrArg (fun z => gamma5 z) h
    dsimp only at hx
    rw [gamma5_square,map_neg] at hx
    rw [sub_eq_iff_eq_add] at hx
    calc
      _ = (1/2:ℂ) • ((2:ℂ) • smoothBandOperator k p v) := by rw [smul_smul]; norm_num
      _ = _ := by rw [hx]; module
  · intro h
    rw [h,smul_smul,show (2:ℂ)*(1/2)=1 by norm_num,one_smul,
      show v-gamma5 v-v = -gamma5 v by abel,map_neg,gamma5_square]

theorem filled_graph (k : ℕ) {p : Momentum} (hp : p≠0) (v : Spin) :
    filled k p v = v ↔ negSpin v = slope (smoothBandWidth k p) (posSpin v) := by
  rw [filled_test,smoothBandOperator,if_neg hp,overlap_graph]
  exact ⟨fun h => add_left_cancel ((pos_neg v).trans h),fun h =>
    (pos_neg v).symm.trans (congrArg (posSpin v + ·) h)⟩

theorem filled_origin (k : ℕ) (v : Spin) :
    filled k 0 v = v ↔ posSpin v = 0 := by
  rw [filled_test,smoothBandOperator,if_pos rfl,ContinuousLinearMap.zero_apply,eq_comm]

theorem filled_iff_vacant_zero (k : ℕ) (p : Momentum) (v : Spin) :
    filled k p v = v ↔ vacant k p v = 0 := by
  constructor
  · intro h
    simpa only [h] using vacant_filled k p v
  · intro h
    simpa only [h,add_zero] using filled_vacant k p v

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.slope
#print axioms XuGap.MagneticGrid.SignedCell.slope_swaps
#print axioms XuGap.MagneticGrid.SignedCell.slope_plus
#print axioms XuGap.MagneticGrid.SignedCell.slope_square
#print axioms XuGap.MagneticGrid.SignedCell.overlap_expression
#print axioms XuGap.MagneticGrid.SignedCell.slope_inverse
#print axioms XuGap.MagneticGrid.SignedCell.overlap_graph
#print axioms XuGap.MagneticGrid.SignedCell.filled_test
#print axioms XuGap.MagneticGrid.SignedCell.filled_graph
#print axioms XuGap.MagneticGrid.SignedCell.filled_origin
#print axioms XuGap.MagneticGrid.SignedCell.filled_iff_vacant_zero

/-!
# Spin action of a normalized alias and the uniform nonprincipal estimate
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix InnerProductSpace
open XuGap.MagneticSpin947
open XuGap.ActualNativeQColor (SOp)
open XuGap.NativeSmoothBandRealDenom947
open XuGap.NativeActualSmoothBand947
open XuGap.NativeSmoothBandAlias947 XuGap.NativeSmoothBandAliasSum947
open XuGap.NativeSmoothBandVector947 XuGap.NativeSmoothBandSpin947
open XuGap.ActualNativeBandInvolution XuGap.ActualNativeBandSignHaar
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 150000

open XuGap.MagneticGammaHermitian947

def mode (l k : ℕ) (p : Momentum) (j : Digit (oddSide l)) : SOp :=
  slope (smoothBandWidth k (aliasPoint l p j))

def coeffMode (l : ℕ) (p : Momentum) (j : Digit (oddSide l)) : ℂ := (amplitude l p j:ℂ)

theorem coeff_nonzero (l : ℕ) (p : Momentum) (hp : ∀ i, |p i| ≤ Real.pi) :
    coeffMode l p (central l) ≠ 0 := Complex.ofReal_ne_zero.mpr (amplitude_pos l p hp).ne'

theorem coeff_real (l : ℕ) (p : Momentum) (j : Digit (oddSide l)) :
    star (coeffMode l p j) = coeffMode l p j := Complex.conj_ofReal _

theorem mode_grouping (l k : ℕ) (p : Momentum) (hp : ∀ i, |p i| ≤ Real.pi) (v : Spin) :
    ∑ j, coeffMode l p j • mode l k p j (coeffMode l p j • v) =
      slope (smoothBandWidth (joinHalf l k) p) v := by
  simp only [mode,coeffMode,slope,ContinuousLinearMap.smul_apply,realSlash_apply,Finset.smul_sum,
    gamma_smul,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro μ _
  rw [←Finset.sum_smul,graph_grouping l k p hp]
  push_cast
  rw [Finset.mul_sum]
  exact congrArg (fun z : ℂ => z • gamma μ v) (Finset.sum_congr rfl (fun j _ => by ring))

theorem lower_off (l : ℕ) (p : Momentum) (hp : ∀ i, |p i| ≤ Real.pi)
    {j : Digit (oddSide l)} (hj : j ≠ central l) :
    Real.pi/(oddSide l:ℝ) ≤ ‖aliasPoint l p j‖ := by
  have he : label l j ≠ 0 := fun e => hj (label_inj l (e.trans (label_central l).symm))
  exact aliasArg_norm_nonprincipal _ (by unfold oddSide; omega) p hp _ he

theorem origin_iff (l : ℕ) (p : Momentum) : aliasPoint l p (central l) = 0 ↔ p = 0 := by
  rw [aliasPoint,label_central,←norm_eq_zero,aliasArg_norm0 _ (by unfold oddSide; omega),
    div_eq_zero_iff, norm_eq_zero,or_iff_left (by unfold oddSide; positivity)]

theorem nonprincipal_ne (l : ℕ) (p : Momentum) (hp : ∀ i, |p i| ≤ Real.pi)
    {j : Digit (oddSide l)} (hj : j ≠ central l) : aliasPoint l p j ≠ 0 := by
  have h : 0 < (oddSide l:ℝ) := by unfold oddSide; positivity
  exact norm_pos_iff.mp ((div_pos Real.pi_pos h).trans_le (lower_off l p hp hj))

def slopePrice : ℝ := 4*((Real.pi^2/2+128*Real.pi^2*axisSum^4)/Real.pi)

theorem slopePrice_pos : 0 < slopePrice := by unfold slopePrice; positivity

theorem slope_bound (r : Momentum) {C : ℝ} (hr : ∀ i, |r i| ≤ C) (v : Spin) :
    ‖slope r v‖ ≤ (4*C)*‖v‖ := by
  rw [slope,ContinuousLinearMap.smul_apply,norm_smul,norm_neg,Complex.norm_I,one_mul,realSlash_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin 4, C*‖v‖ := Finset.sum_le_sum fun i _ => by
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,gamma_norm]
      exact mul_le_mul_of_nonneg_right (hr _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]

theorem mode_bound (l k : ℕ) (p : Momentum) (hp : ∀ i, |p i| ≤ Real.pi)
    {j : Digit (oddSide l)} (hj : j ≠ central l) (v : Spin) :
    ‖mode l k p j v‖ ≤ (slopePrice * oddSide l) * ‖v‖ := by
  have hL : 0 < (oddSide l:ℝ) := by unfold oddSide; positivity
  have hq := alias_cube l p hp j
  have hv := smoothGraphVector_uniform (oddSide k) (by unfold oddSide; omega) (centeredAliases k)
    (centeredAliases_zero k) _ hq (norm_ne_zero_iff.mpr (nonprincipal_ne l p hp hj))
    (fun r hr => centeredAliases_arg k _ hq r hr)
  have hr (i : Fin 4) : |smoothBandWidth k (aliasPoint l p j) i| ≤
      (Real.pi^2/2+128*Real.pi^2*axisSum^4)/(Real.pi / (oddSide l:ℝ)) :=
    (hv i).trans (div_le_div_of_nonneg_left (by positivity)
      (div_pos Real.pi_pos hL) (lower_off l p hp hj))
  refine (slope_bound _ hr v).trans_eq ?_
  unfold slopePrice
  rw [div_div_eq_mul_div]
  ring

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.mode
#print axioms XuGap.MagneticGrid.SignedCell.coeffMode
#print axioms XuGap.MagneticGrid.SignedCell.coeff_nonzero
#print axioms XuGap.MagneticGrid.SignedCell.coeff_real
#print axioms XuGap.MagneticGrid.SignedCell.mode_grouping
#print axioms XuGap.MagneticGrid.SignedCell.lower_off
#print axioms XuGap.MagneticGrid.SignedCell.origin_iff
#print axioms XuGap.MagneticGrid.SignedCell.nonprincipal_ne
#print axioms XuGap.MagneticGrid.SignedCell.slopePrice
#print axioms XuGap.MagneticGrid.SignedCell.slopePrice_pos
#print axioms XuGap.MagneticGrid.SignedCell.slope_bound
#print axioms XuGap.MagneticGrid.SignedCell.mode_bound
