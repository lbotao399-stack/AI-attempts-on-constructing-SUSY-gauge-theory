import SignedCellStencil
import SignedCellTree
import SignedCellGrams

/-!
# Finite signed column with all centered displacements before periodization
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength displacementEquiv)
open XuGap.ActualNativeTorusWeight
open XuGap.ActualNativeQColor (SOp COp spinLiftCLM spinLiftCLM_apply)
open XuGap.ActualNativeColorMatrix
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualStationaryCountableMarkedProduct948 (positive_product_sum)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1300000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {m L : ℕ} {I J K H : Type} {a b δ : ℝ}

open XuGap.ActualNativePhysicalSignDefect
open Matrix

variable [NeZero m] [NeZero L] (V : Links m L)

def smoothColumn (V : Links m L) :=
  lift V (anchor L) (digits L) (coeff (smoothRow L))

def smoothTerm (V : Links m L) (r : Index) :=
  block r (fun (x : Site m) (i : Unit) (j : Digit L) =>
    ((prob L r j:ℂ)*smoothWeight L) • travel V (anchor L) (digits L) x i j r)

theorem smooth_atom (r : Index) :
    atom V (anchor L) (digits L) r (coeff (smoothRow L) r) = smoothTerm V r := by
  rw [atom,smoothTerm]
  apply congrArg (block r)
  funext x i j
  cases i
  simp only [carried,smooth_coeff,spinLift_smul,spinLift_one,smul_mul_assoc,one_mul]

theorem smooth_sum :
    smoothColumn V = ∑ r ∈ cellSupport L, smoothTerm V r := by
  unfold smoothColumn lift
  rw [tsum_eq_sum (s:=cellSupport L)]
  · exact Finset.sum_congr rfl fun r _ => smooth_atom V r
  · intro r hr
    have hz : coeff (smoothRow L) r = 0 := by
      ext ⟨⟩ i : 1
      rw [smooth_coeff,prob_outside i hr,Complex.ofReal_zero,zero_mul]
      exact zero_smul ℂ (1:SOp)
    rw [hz,atom_zero]

omit [NeZero m] in
theorem support_rate (hl : a*L ≤ nativeRate)
    {r : Index} (hr : r ∈ cellSupport L) :
    Real.exp (a * reach L r) ≤ Real.exp (12*nativeRate) := by
  obtain ⟨⟨j,i⟩,_,rfl⟩ := Finset.mem_image.mp hr
  have hn := carry_length j i
  apply Real.exp_le_exp.mpr
  rw [reach,←mul_assoc]
  exact (mul_le_mul hl (by linarith : 4+indexLength (carry (shiftOf j) i) ≤ 12)
    (by linarith [length_nonneg (carry (shiftOf j) i)]) nativeRate_nonneg).trans_eq (by ring)

theorem smooth_cell (ha : 0 ≤ a) (hl : a*L ≤ nativeRate)
    {r : Index} (hr : r ∈ cellSupport L)
    (x y : Site m) (i : Unit × CIndex) (j : Digit L × CIndex) :
    weight m a (anchor L) (digits L) (x,i) (y,j) * ‖smoothTerm V r (x,i) (y,j)‖ ≤
    if y = torusShift m x r then Real.exp (12*nativeRate) * (prob L r j.1 * ‖smoothWeight L‖)
    else 0 := by
  by_cases he : y=torusShift m x r
  · subst y
    simp only [smoothTerm,block,if_true]
    refine mul_le_mul ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (dist_jump (anchor L) (digits L) x i j r) ha)).trans (support_rate hl hr))
      ((colorEntry_norm _ _ _).trans ?_) (norm_nonneg _) (Real.exp_pos _).le
    exact (amp _ _ (travel_norm V _ _ _ _ _ _)).trans_eq (by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (prob_nonneg _ _)])
  · simp [smoothTerm,block,he]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.smoothColumn
#print axioms XuGap.MagneticGrid.SignedCell.smoothTerm
#print axioms XuGap.MagneticGrid.SignedCell.smooth_atom
#print axioms XuGap.MagneticGrid.SignedCell.smooth_sum
#print axioms XuGap.MagneticGrid.SignedCell.support_rate
#print axioms XuGap.MagneticGrid.SignedCell.smooth_cell

/-!
# No cell volume loss in either fixed-offset sum
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength displacementEquiv)
open XuGap.ActualNativeTorusWeight
open XuGap.ActualNativeQColor (SOp COp spinLiftCLM spinLiftCLM_apply)
open XuGap.ActualNativeColorMatrix
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualStationaryCountableMarkedProduct948 (positive_product_sum)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1300000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {m L : ℕ} {I J K H : Type} {a b δ : ℝ}

open XuGap.ActualNativePhysicalSignDefect
open Matrix

variable [NeZero m] [NeZero L] (V : Links m L)

theorem sum_shifted {f : Site m → ℝ} (v : Digit L) (s : Index → Site m)
    (hf : ∀ y, f y ≤ ∑ r ∈ cellSupport L, if y = s r then
      Real.exp (12*nativeRate)*(prob L r v*‖smoothWeight L‖) else 0) :
    ∑ y, f y ≤ Real.exp (12*nativeRate)*‖smoothWeight L‖ := by
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun y _ => hf y)).trans_eq ?_
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,←Finset.mul_sum,
    ←Finset.sum_mul,prob_sum,one_mul]

theorem smooth_point (ha : 0 ≤ a) (hl : a*L ≤ nativeRate)
    (x y : Site m) (i : Unit × CIndex) (j : Digit L × CIndex) :
    weight m a (anchor L) (digits L) (x,i) (y,j) * ‖smoothColumn V (x,i) (y,j)‖ ≤
      ∑ r ∈ cellSupport L, if y=torusShift m x r then
        Real.exp (12*nativeRate)*(prob L r j.1*‖smoothWeight L‖) else 0 := by
  rw [smooth_sum,Matrix.sum_apply]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (zero_le_one.trans
    (weight_ge ha (anchor L) (digits L) (x,i) (y,j)))).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun r hr => smooth_cell V ha hl hr x y i j

theorem offset_row (ha : 0 ≤ a) (hl : a*L ≤ nativeRate)
    (x : Site m) (i : Unit × CIndex) (j : Digit L × CIndex) :
    ∑ y, weight m a (anchor L) (digits L) (x,i) (y,j) * ‖smoothColumn V (x,i) (y,j)‖ ≤
      Real.exp (12*nativeRate)*‖smoothWeight L‖ :=
  sum_shifted j.1 (fun r => torusShift m x r) fun y => smooth_point V ha hl x y i j

theorem offset_col (ha : 0 ≤ a) (hl : a*L ≤ nativeRate)
    (y : Site m) (i : Unit × CIndex) (j : Digit L × CIndex) :
    ∑ x, weight m a (anchor L) (digits L) (x,i) (y,j) * ‖smoothColumn V (x,i) (y,j)‖ ≤
      Real.exp (12*nativeRate)*‖smoothWeight L‖ := by
  apply sum_shifted j.1 (fun r => torusShift m y (-r))
  intro x
  refine (smooth_point V ha hl x y i j).trans_eq ?_
  exact Finset.sum_congr rfl fun r _ => by simp only [shift_iff x y r]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.sum_shifted
#print axioms XuGap.MagneticGrid.SignedCell.smooth_point
#print axioms XuGap.MagneticGrid.SignedCell.offset_row
#print axioms XuGap.MagneticGrid.SignedCell.offset_col

/-!
# Two physical weights for the rectangular smooth kernel
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength displacementEquiv)
open XuGap.ActualNativeTorusWeight
open XuGap.ActualNativeQColor (SOp COp spinLiftCLM spinLiftCLM_apply)
open XuGap.ActualNativeColorMatrix
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualStationaryCountableMarkedProduct948 (positive_product_sum)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1300000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {m L : ℕ} {I J K H : Type} {a b δ : ℝ}

open XuGap.ActualNativePhysicalSignDefect
open Matrix

variable [NeZero m] [NeZero L] (V : Links m L)

def endCost := 12 * Real.exp (12*nativeRate)

omit [NeZero m] [NeZero L] in
theorem end_pos : 0 < endCost := by unfold endCost; positivity

theorem smooth_row (ha : 0 ≤ a) (hl : a*L ≤ nativeRate) (x : Node m Unit) :
    ∑ y, weight m a (anchor L) (digits L) x y * ‖smoothColumn V x y‖ ≤
      endCost*(L:ℝ)^4*‖smoothWeight L‖ := by
  rcases x with ⟨x,i⟩
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  refine (Finset.sum_le_sum fun j _ => offset_row V ha hl x i j).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,
    show Fintype.card CIndex = 12 by decide,Digit,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,endCost]
  ring

theorem smooth_col (ha : 0 ≤ a) (hl : a*L ≤ nativeRate) (y : Node m (Digit L)) :
    ∑ x, weight m a (anchor L) (digits L) x y * ‖smoothColumn V x y‖ ≤
      endCost*‖smoothWeight L‖ := by
  rcases y with ⟨y,j⟩
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  refine (Finset.sum_le_sum fun i _ => offset_col V ha hl y i j).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_unit,
    show Fintype.card CIndex = 12 by decide,nsmul_eq_mul,Nat.cast_mul,Nat.cast_one,
    Nat.cast_ofNat,endCost]
  ring

theorem smooth_bound (ha : 0 ≤ a) (hl : a*L ≤ nativeRate) :
    Both (weight m a (anchor L) (digits L)) (smoothColumn V) (endCost*(L:ℝ)^2) := by
  have hp := end_pos.le
  have he : endCost*(L:ℝ)^4*‖smoothWeight L‖ ≤ endCost*(L:ℝ)^2 := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (box_weight_le (smoothWeight_bound L)) hp
  exact ⟨fun x => (smooth_row V ha hl x).trans he,
    fun y => (smooth_col V ha hl y).trans ((mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hp (one_le_pow₀ width)) (norm_nonneg _)).trans he)⟩

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.endCost
#print axioms XuGap.MagneticGrid.SignedCell.end_pos
#print axioms XuGap.MagneticGrid.SignedCell.smooth_row
#print axioms XuGap.MagneticGrid.SignedCell.smooth_col
#print axioms XuGap.MagneticGrid.SignedCell.smooth_bound

/-!
# Smooth reference with the wave correction on both chiral columns
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength displacementEquiv)
open XuGap.ActualNativeTorusWeight
open XuGap.ActualNativeQColor (SOp COp spinLiftCLM spinLiftCLM_apply)
open XuGap.ActualNativeColorMatrix
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualStationaryCountableMarkedProduct948 (positive_product_sum)
set_option maxHeartbeats 1300000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {m L : ℕ} {I J K H : Type} {a b δ : ℝ}

open Matrix
open XuGap.ActualNativePhysicalSignDefect
open XuGap.ActualNativeTorusLift (Torus)
open scoped Matrix.L2OpNorm

variable [NeZero m] [NeZero L]
variable {V : Links m L} {A : Config m}
variable {S : Matrix (Node m Unit) (Node m (Digit L)) ℂ}
variable {C : Matrix (Node m (Digit L)) (Node m (Digit L)) ℂ}
variable {F : Sym Unit (Digit L)} {f : Extension Unit (Digit L)}
variable {D E c R B : ℝ}


theorem column_wave {z : ℂ} (hz : ‖z-1‖ ≤ δ) (hd : δ ≤ 1)
    (ha : 0 ≤ a) (hl : a*L ≤ nativeRate) (V : Links m L) :
    Both (weight m a (anchor L) (digits L)) (z • smoothColumn V)
      (2*endCost*(L:ℝ)^18) ∧
    Both (weight m a (anchor L) (digits L)) (z • smoothColumn V-smoothColumn V)
      (endCost*δ*(L:ℝ)^18) := by
  have h := smooth_bound V ha hl
  have he := h.mono (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (width (L:=L)) (by decide : 2 ≤ 18)) end_pos.le)
  have hp : 0 ≤ endCost*(L:ℝ)^18 := mul_nonneg end_pos.le (by positivity)
  have hw : ‖z‖ ≤ 2 := by
    have h1 := norm_sub_norm_le z (1:ℂ)
    rw [norm_one] at h1
    linarith
  constructor
  · exact (he.smul z).mono ((mul_le_mul_of_nonneg_right hw hp).trans_eq (by ring))
  · rw [show z • smoothColumn V-smoothColumn V=(z-1) • smoothColumn V by
      rw [sub_smul,one_smul]]
    exact (he.smul (z-1)).mono ((mul_le_mul_of_nonneg_right hz hp).trans_eq (by ring))

theorem smooth_data (k l : ℕ) {z : ℂ} (hz : ‖z-1‖ ≤ δ)
    (h : control L b nativeRate (Real.exp (8*nativeRate)) endCost (2*endCost) B δ)
    (hl : loss δ ≤ 1/2)
    (hv : loops V.A δ) (hc : loops A δ) (hs : Compatible V A δ)
    (hg : Both (weight m (rate L b) (digits L) (digits L)) C δ)
    (hf : CornerFrame (freeTransfer (smoothRow L)*pairBand L k l)
      (mask (retained L)) (pairBand L k l) (B*(L:ℝ))) :
    PairData V A k l (z • smoothColumn V) C (smoothRow L) (smoothExtension L)
      b nativeRate (Real.exp (8*nativeRate)) endCost (2*endCost) B δ := by
  obtain ⟨ha,hr⟩ := h.rate le_rfl
  have hu := (show Uniform _ _ _ _ _ _ _ _ _ from h)
  have hd : δ ≤ 1 :=
    (le_mul_of_one_le_right hu.curvature (one_le_pow₀ width)).trans hu.small
  obtain ⟨hw,he⟩ := column_wave hz hd ha.le hr V
  exact ⟨le_rfl,native_positive,(Real.exp_pos _).le,end_pos.le,mul_nonneg (by norm_num) end_pos.le,
    hv,hc,hs,h,hl,smooth_strip L nativeRate_nonneg,hg,hw,he,hf⟩

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.column_wave
#print axioms XuGap.MagneticGrid.SignedCell.smooth_data
