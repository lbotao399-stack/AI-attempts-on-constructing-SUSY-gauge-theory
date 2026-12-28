import SlotTransport

/-!
# A dimension-free bound on a routed pair, with both fermionic signs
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

structure Stencil where
  coeff : ℂ
  first : RoutedSlot
  second : RoutedSlot

def Stencil.eval (i : Stencil) (A : Config n) (f : Site n → ℝ) (x : Site n) : TwoSlot n :=
  ((f x:ℂ)*i.coeff,i.first.atSite A x,i.second.atSite A x)

def Stencil.test (i : Stencil) (y z : Fiber) :=
  i.coeff*(i.first.test y*i.second.test z-i.second.test y*i.first.test z)

def orderedTest (i j : RoutedSlot) (u v : Fields n) (x : Site n) :=
  i.test (u x)*j.test (v x)

omit [NeZero n] in
theorem ordered_price (i j : RoutedSlot) (u v : Fields n) :
    ∑ x, ‖orderedTest i j u v x‖ ≤ ‖u‖*‖v‖ := by
  refine le_trans (b:=∑ x, ‖u x‖*‖v x‖) ?_ ?_
  · apply sum_le_sum
    intro x _
    rw [orderedTest,norm_mul]
    exact _root_.mul_le_mul (i.upper _) (j.upper _) (norm_nonneg _) (norm_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

omit [NeZero n] in
theorem test_sub (i : RoutedSlot) (y z : Fiber) : i.test (y-z) = i.test y-i.test z := by
  simp only [RoutedSlot.test,PiLp.sub_apply,star_sub]
  split <;> simp

omit [NeZero n] in
theorem ordered_change (i j : RoutedSlot) (u v w t : Fields n) :
    ∑ x, ‖orderedTest i j u v x-orderedTest i j w t x‖ ≤
      ‖u-w‖*‖v‖+‖w‖*‖v-t‖ := by
  refine (le_trans ?_ (add_le_add (ordered_price i j (u-w) v) (ordered_price i j w (v-t))))
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro x _
  simp only [orderedTest,PiLp.sub_apply,test_sub,sub_mul,mul_sub]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

def shiftedRead (d : Band A B) (i : RoutedSlot) (u : Fields n) :=
  pathField (seam A) i.path (particle d u)

theorem shifted_price (d : Band A B) (i : RoutedSlot) (u : Fields n) :
    ‖shiftedRead d i u‖ ≤ ‖u‖ := by
  rw [shiftedRead,path_isometry]
  exact particle_contract d u

theorem ordered_slot_change (hn : 8 ≤ n) (p : 0 ≤ D) (h : loops (seam A) (D*(n:ℝ)⁻¹^2))
    (d : Band A B) (i j : RoutedSlot) (hu : u ∈ missing d.F) (hv : v ∈ missing d.F)
    (a : ‖u‖ = 1) (b : ‖v‖ = 1) :
    (∑ x, ‖orderedTest i j (shiftedRead d i u) (shiftedRead d j v) x -
      orderedTest i j u v x‖) ≤
      shiftPrice D B * (2+i.path.length+j.path.length) * (n:ℝ)⁻¹ := by
  refine (ordered_change i j _ _ _ _).trans ?_
  refine (add_le_add (_root_.mul_le_mul (projected_path hn p h d i.path hu)
    (shifted_price d j v) (norm_nonneg _) ((norm_nonneg _).trans (projected_path hn p h d _ hu)))
    (mul_le_mul_of_nonneg_left (projected_path hn p h d j.path hv) (norm_nonneg u))).trans_eq ?_
  rw [a,b]
  ring

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.ordered_price
#print axioms XuGap.MagneticGrid.test_sub
#print axioms XuGap.MagneticGrid.ordered_change
#print axioms XuGap.MagneticGrid.shifted_price
#print axioms XuGap.MagneticGrid.ordered_slot_change
