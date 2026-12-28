import SlotForms

/-!
# Displacement of one complete two-slot coefficient over all sites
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

def Stencil.list (i : Stencil) (A : Config n) (f : Site n → ℝ) :=
  (univ : Finset (Site n)).toList.map (i.eval (seam A) f)

def Stencil.price (i : Stencil) :=
  2 * ‖i.coeff‖ * (2+(i.first.path.length:ℝ)+i.second.path.length)

def changed (d : Band A B) (i j : RoutedSlot) (u v : Fields n) (x : Site n) :=
  orderedTest i j (shiftedRead d i u) (shiftedRead d j v) x - orderedTest i j u v x

theorem short_eval (d : Band A B) (i : Stencil) (f : Site n → ℝ) (u v : Fields n) (x : Site n) :
    shortRead d (i.eval (seam A) f x) u v - (f x:ℂ)*i.test (u x) (v x) =
      (f x:ℂ)*i.coeff * (changed d i.first i.second u v x - changed d i.second i.first u v x) := by
  simp only [shortRead,Stencil.eval,minorPair,RoutedSlot.read,Stencil.test,changed,
    orderedTest,shiftedRead]
  ring

theorem twoForm_sites (d : Band A B) (i : Stencil) (f : Site n → ℝ) (u v : Fields n) :
    twoForm d (i.list A f) u v = ∑ x, shortRead d (i.eval (seam A) f x) u v := by
  simp only [twoForm,Stencil.list,List.map_map,Function.comp_def,sum_map_toList]

theorem short_sum (hn : 8 ≤ n) (p : 0 ≤ D) (h : loops (seam A) (D*(n:ℝ)⁻¹^2))
    (d : Band A B) (i : Stencil) (pf : unitTest f) (hu : u ∈ missing d.F) (hv : v ∈ missing d.F)
    (a : ‖u‖ = 1) (b : ‖v‖ = 1) :
    ‖twoForm d (i.list A f) u v - ∑ x, (f x:ℂ)*i.test (u x) (v x)‖ ≤
      i.price*shiftPrice D B*(n:ℝ)⁻¹ := by
  rw [twoForm_sites,←sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b:=∑ x, ‖i.coeff‖ * (‖changed d i.first i.second u v x‖+
    ‖changed d i.second i.first u v x‖)) ?_ ?_
  · refine sum_le_sum fun x _ => ?_
    rw [short_eval,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact _root_.mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (pf x))
      (norm_sub_le _ _) (norm_nonneg _) (norm_nonneg _)
  rw [←mul_sum,sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (ordered_slot_change hn p h d i.first i.second hu hv a b)
    (ordered_slot_change hn p h d i.second i.first hu hv a b)) (norm_nonneg i.coeff)).trans_eq ?_
  rw [Stencil.price]
  ring

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.short_eval
#print axioms XuGap.MagneticGrid.twoForm_sites
#print axioms XuGap.MagneticGrid.short_sum
