import SlotSupport

/-!
# Original leading word cost from the rooted coefficient norm alone
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Op Slot)
open XuGap.ActualMagneticSignedPaths (Step stepVector opposite stepVector_opposite opposite_opposite axisBlocks)
open XuGap.ActualNativeTorusWeight (torusShift torusShift_add torusShift_zero)
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualMagneticPathTransport
open XuGap.ActualNativeFinitePath
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativeInverseSum (liftFreq radius)
open XuGap.MagneticSpin947 (Spin)
variable {n : ℕ} [NeZero n] {A : Config n} {δ D : ℝ}
open XuGap.ActualNativeBandKernel (KOp KOp_weighted_summable KOp_weighted_uniform)
open XuGap.ActualNativeSobolev (freqEnergy freqEnergy_nonneg)
open XuGap.ActualNativeInverseSum (freq_comparison liftFreq_radius_pos invRadius invRadius_nonneg)
variable {M R : ℝ}

open XuGap.NativeFourierGradient947 (coordinateStep)
variable {B : ℝ} {d : Band A B} {u v w t : Fields n}
open Matrix
variable {s : Selection} {K : ℕ}
variable {f g : Site n → ℝ}
variable {L : List Stencil} {r b e : ℝ}

omit [NeZero n] in
theorem stencil_coefficient (i : Stencil) : ‖i.coeff‖ ≤ i.price := by
  unfold Stencil.price
  have a := norm_nonneg i.coeff
  linarith only [a,mul_nonneg a (Nat.cast_nonneg i.first.path.length),
    mul_nonneg a (Nat.cast_nonneg i.second.path.length)]

omit [NeZero n] in
theorem stencilPrice_nonneg (L : List Stencil) : 0 ≤ stencilPrice L := by
  induction L with
  | nil => exact le_rfl
  | cons i L ih => exact add_nonneg ((norm_nonneg _).trans (stencil_coefficient i)) ih

def stencilMass (L : List Stencil) := (L.map fun i => ‖i.coeff‖).sum

omit [NeZero n] in
theorem stencilMass_nonneg (L : List Stencil) : 0 ≤ stencilMass L := by
  induction L with
  | nil => exact le_rfl
  | cons i L ih => exact add_nonneg (norm_nonneg i.coeff) ih

omit [NeZero n] in
theorem short_price (L : List Stencil) {R : ℝ} (a : ∀ i ∈ L,
    (i.first.path.length:ℝ) ≤ R ∧ (i.second.path.length:ℝ) ≤ R) :
    stencilPrice L ≤ 4*(1+R)*stencilMass L := by
  induction L with
  | nil => simp [stencilMass,stencilPrice]
  | cons i L ih =>
    rw [show stencilPrice (i::L) = i.price + stencilPrice L from rfl,
      show stencilMass (i::L) = ‖i.coeff‖ + stencilMass L from rfl,mul_add]
    refine add_le_add ?_ (ih (fun y hy => a y (List.mem_cons_of_mem _ hy)))
    have e := a i List.mem_cons_self
    unfold Stencil.price
    linarith only [mul_le_mul_of_nonneg_left e.1 (norm_nonneg i.coeff),
      mul_le_mul_of_nonneg_left e.2 (norm_nonneg i.coeff)]

theorem one_stencil_cost (i : Stencil) (A : Config n) (pf : unitTest f) (r : ℝ) :
    wordCost r (asWords (i.list A f)) ≤ 144*r^2*‖i.coeff‖*(n:ℝ)^4 := by
  have a : Fintype.card (Site n) = n^4 := by simp [Site]; ring
  have e (x : Site n) : wordWeight r ((f x:ℂ)*i.coeff,
      [i.first.atSite (seam A) x,i.second.atSite (seam A) x]) ≤ 144*r^2*‖i.coeff‖ := by
    simp only [wordWeight,wordSize,List.length_cons,List.length_nil,List.map_cons,
      List.map_nil,List.prod_cons,List.prod_nil,mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have m := mul_le_of_le_one_left (norm_nonneg i.coeff) (pf x)
    have z := norm_nonneg i.coeff
    refine (_root_.mul_le_mul m (mul_le_mul_of_nonneg_left
      (_root_.mul_le_mul (routed_cost i.first (seam A) x) (routed_cost i.second (seam A) x)
       (slotSum_nonneg _) (by norm_num)) (sq_nonneg r))
       (mul_nonneg (sq_nonneg r) (mul_nonneg (slotSum_nonneg _) (slotSum_nonneg _))) z).trans_eq ?_
    ring
  simp only [wordCost,asWords,Stencil.list,List.map_map,Function.comp_def,sum_map_toList]
  exact (sum_le_sum fun x _ => e x).trans_eq (by rw [sum_const,card_univ,a,nsmul_eq_mul,Nat.cast_pow,mul_comm])

theorem stencil_word_cost (L : List Stencil) (A : Config n) (pf : unitTest f) (r : ℝ) :
    wordCost r (asWords (stencilList L A f)) ≤ 144*r^2*stencilMass L*(n:ℝ)^4 := by
  induction L with
  | nil => simp [wordCost,asWords,stencilList,stencilMass]
  | cons i L ih =>
    rw [show stencilList (i::L) A f = i.list A f ++ stencilList L A f from rfl,asWords_append,
      wordCost_append,show stencilMass (i::L) = ‖i.coeff‖+stencilMass L from rfl,mul_add,add_mul]
    exact add_le_add (one_stencil_cost i A pf r) ih

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.stencil_coefficient
#print axioms XuGap.MagneticGrid.stencilPrice_nonneg
#print axioms XuGap.MagneticGrid.stencilMass_nonneg
#print axioms XuGap.MagneticGrid.short_price
#print axioms XuGap.MagneticGrid.one_stencil_cost
#print axioms XuGap.MagneticGrid.stencil_word_cost
