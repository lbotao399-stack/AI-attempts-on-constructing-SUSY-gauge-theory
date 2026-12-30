import Regularity.Deck
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Separated translates of compactly supported smooth spinor tests
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)


theorem shifted (k : Shift) : ContDiff ℝ ∞ (shiftVec k) :=
  contDiff_id.add (contDiff_const (c:=fun j => (k j:ℝ)))

theorem shift_dist (k : Shift) (x y : Vec) :
    dist (shiftVec k x) (shiftVec k y) = dist x y :=
  dist_add_right x y (fun i => (k i:ℝ))

theorem shift_back (k : Shift) (x : Vec) : shiftVec (-k) (shiftVec k x) = x := by
  rw [←shift_add,neg_add_cancel,shift_zero]

theorem shift_forward (k : Shift) (x : Vec) : shiftVec k (shiftVec (-k) x) = x := by
  rw [←shift_add,add_neg_cancel,shift_zero]

theorem nearby {k l : Shift} {x a : Vec}
    (h : dist (shiftVec (-k) x) a < 1/2)
    (g : dist (shiftVec (-l) x) a < 1/2) : k = l := by
  have b := dist_triangle (shiftVec (-k) x) a (shiftVec (-l) x)
  rw [dist_comm a] at b
  have t : dist (shiftVec (-k) x) (shiftVec (-l) x) < 1 := by linarith only [b,h,g]
  rw [dist_eq_norm] at t
  funext i
  have u := (norm_le_pi_norm (shiftVec (-k) x - shiftVec (-l) x) i).trans_lt t
  simp only [Pi.sub_apply,shiftVec,Pi.neg_apply,Int.cast_neg,Real.norm_eq_abs,
    add_sub_add_left_eq_sub,neg_sub_neg] at u
  have m : |l i - k i| < 1 := by exact_mod_cast u
  rw [abs_lt] at m
  omega

def bump (a : Vec) : ContDiffBump a := ⟨1/8,1/4,by norm_num,by norm_num⟩

def slot (a : Vec) (v : Fiber) (k : Shift) (x : Vec) :=
  fiberAct (twistRead k (shiftVec (-k) x)) (bump a (shiftVec (-k) x) • v)

theorem slot_smooth (a : Vec) (v : Fiber) (k : Shift) :
    ContDiff ℝ ∞ (slot a v k) :=
  (twist_smooth k ((bump a).contDiff.smul (contDiff_const (c:=v)))).comp (shifted (-k))

theorem slot_zero {a x : Vec} {k : Shift} (v : Fiber)
    (h : 1/4 ≤ dist (shiftVec (-k) x) a) : slot a v k x = 0 := by
  rw [slot,(bump a).zero_of_le_dist h,zero_smul,map_zero]

theorem slot_move (a : Vec) (v : Fiber) (k l : Shift) (x : Vec) :
    slot a v (k+l) (shiftVec k x) = fiberAct (twistRead k x) (slot a v l x) := by
  have b : shiftVec (-(k+l)) (shiftVec k x) = shiftVec (-l) x := by
    rw [←shift_add,show -(k+l)+k = -l by abel]
  unfold slot
  rw [b,←cocycle,shift_forward]

def probe (a : Vec) (v : Fiber) (x : Vec) := ∑' k, slot a v k x

theorem probe_eval {a x : Vec} {k : Shift} (v : Fiber)
    (h : dist (shiftVec (-k) x) a < 1/2) : probe a v x = slot a v k x := by
  apply tsum_eq_single k
  intro l ne
  apply slot_zero
  have b : ¬dist (shiftVec (-l) x) a < 1/2 := fun u => ne (nearby u h)
  linarith

#print axioms XuGap.MagneticGrid.Regularity.shifted
#print axioms XuGap.MagneticGrid.Regularity.shift_dist
#print axioms XuGap.MagneticGrid.Regularity.shift_back
#print axioms XuGap.MagneticGrid.Regularity.shift_forward
#print axioms XuGap.MagneticGrid.Regularity.nearby
#print axioms XuGap.MagneticGrid.Regularity.bump
#print axioms XuGap.MagneticGrid.Regularity.slot
#print axioms XuGap.MagneticGrid.Regularity.slot_smooth
#print axioms XuGap.MagneticGrid.Regularity.slot_zero
#print axioms XuGap.MagneticGrid.Regularity.slot_move
#print axioms XuGap.MagneticGrid.Regularity.probe
#print axioms XuGap.MagneticGrid.Regularity.probe_eval

end XuGap.MagneticGrid.Regularity
