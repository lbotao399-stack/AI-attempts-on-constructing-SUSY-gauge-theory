import XuGap.SectorCharges
import XuGap.AxisMotion
import XuGap.Transfer

/-!
# Time derivatives of the actual compact dilation profiles

The direction is the time vector of the joint spectral representation.
All constants are fixed before choosing a radius or energy interval.
-/
noncomputable section
open Filter Topology Set
open scoped ContDiff ENat
namespace XuGap

open MeasureTheory

theorem axis_hook_zero : axis 0 = hookUnit 0 := by
  ext i
  cases i using Fin.cases with
  | zero =>
    change (1 : ℝ) = _
    simp [hookUnit,EuclideanSpace.single_apply]
  | succ i =>
    change (0 : ℝ) = _
    simp [hookUnit,EuclideanSpace.single_apply]

def hookJet (f : HookFn) : ℕ → HookFn
  | 0 => f
  | n+1 => hookD 0 (hookJet f n)

theorem hookJet_support (f : HookFn) (hf : HasCompactSupport f.val) (n : ℕ) :
    HasCompactSupport (hookJet f n).val := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    exact IsCompact.of_isClosed_subset ih (isClosed_tsupport _) (hookD_support 0 (hookJet f n))

def timeProfile (f : HookFn) (hf : HasCompactSupport f.val) : Profiles Momentum (axis 0) where
  f n x := (hookJet f n).val x
  cont n := Complex.continuous_ofReal.comp (hook_smooth _).continuous
  supp n := (hookJet_support f hf n).comp_left (g := Complex.ofReal) (by simp)
  diff n x := by
    rw [axis_hook_zero]
    have h := ((hook_diff (hookJet f n)) x).hasFDerivAt.hasLineDerivAt (hookUnit 0)
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h

def chargeProfile (j : HookIdx) (p : TripleIndex) : Profiles Momentum (axis 0) :=
  timeProfile (hookComponent (hookAxis j) p) (hookComponent_compact (hookAxis j) p)

theorem chargeProfile_value (j : HookIdx) (p : TripleIndex) (x : Momentum) :
    (chargeProfile j p).f 0 x = hookProfile (hookAxis j) p x := rfl

def chargeCost (j : HookIdx) (k : ℕ) :=
  ∑ p : TripleIndex, ∫ x, ‖(chargeProfile j p).f k x‖

theorem chargeCost_nonneg (j : HookIdx) (k : ℕ) : 0 ≤ chargeCost j k :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _

#print axioms XuGap.axis_hook_zero
#print axioms XuGap.hookJet_support
#print axioms XuGap.chargeProfile_value
#print axioms XuGap.chargeCost_nonneg

end XuGap
