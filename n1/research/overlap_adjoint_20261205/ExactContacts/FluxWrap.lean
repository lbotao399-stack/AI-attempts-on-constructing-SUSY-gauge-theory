import ExactContacts.Seams
import ExactContacts.SiteLaw

/-! # Moving the two generating seams on the physical period -/

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open MeasureTheory Filter Topology
open LatticeGap LatticeGap.Xi LatticeMove LatticeDag.Exchange
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.NativePTransitions947 XuGap.NativePTransitionCocycle947
open XuGap.NativePSU2947 XuGap.MagneticGrid
open XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open ExactContacts.Marked ExactContacts.Curvature
namespace ExactContacts.FluxShift

variable {n : ℕ} [NeZero n]

def turns (d : Fin 4 → ℤ) (x : Site n) : Shift :=
  fun i => wraps n (d i) (coord x i)

theorem turn_value (d : Fin 4 → ℤ) (x : Site n) (i : Fin 4) :
    ((coord (shiftSite d x) i).val : ℤ) = (coord x i).val + d i - n * turns d x i := by
  rw [coord_shift,add_cls]
  rfl

theorem step_shift (d : Fin 4 → ℤ) (x : Site n) (i : Fin 4) :
    shiftSite d (advance x i) = advance (shiftSite d x) i :=
  (LatticeMove.translate d).step x i

theorem wind_value (x : Site n) (i j : Fin 4) :
    ((coord (advance x i) j).val : ℤ) =
      (coord x j).val + (if j = i then 1 else 0) - n * wind x i j := by
  by_cases h : j = i
  · subst j
    rw [coord_advance,if_pos rfl,if_pos rfl,Fin.val_add,Fin.val_one',Nat.add_mod_mod]
    unfold wind
    split
    · next q =>
      rw [Pi.single_eq_same,q,Nat.mod_self]
      omega
    · next q =>
      rw [Pi.zero_apply,mul_zero,Nat.mod_eq_of_lt (by omega)]
      omega
  · rw [coord_advance,if_neg h,if_neg h]
    unfold wind
    split <;> simp [Pi.single_apply,h]

theorem turn_step (d : Fin 4 → ℤ) (x : Site n) (i j : Fin 4) :
    turns d (advance x i) j =
      turns d x j + wind (shiftSite d x) i j - wind x i j := by
  have h := turn_value d (advance x i) j
  rw [step_shift,wind_value,wind_value,turn_value] at h
  apply mul_left_cancel₀ (show (n:ℤ) ≠ 0 by exact_mod_cast NeZero.ne n)
  linarith only [h]

end ExactContacts.FluxShift
