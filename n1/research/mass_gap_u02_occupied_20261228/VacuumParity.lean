import XuGap.CenteredEquation
import XuGap.ExteriorParity

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Evenness of the original ket, including singular fields
-/

variable {n : ℕ} [NeZero n] (U : Config n)

theorem original_parity (a : Bra (Slot n)) :
    original U (parity a) = original U a := by
  suffices (original U).comp parity = original U from DFunLike.congr_fun this a
  apply blade_ext
  intro k f
  rw [LinearMap.comp_apply,parity_blade,map_smul,original,field_read]
  rcases Nat.even_or_odd k with h|h
  · rw [h.neg_one_pow,one_smul]
  · rw [field_odd h,smul_zero]

theorem original_odd {a : Bra (Slot n)} (ha : parity a = -a) :
    original U a = 0 := by
  have h := original_parity U a
  rw [ha,map_neg] at h
  linear_combination -h / 2

def signOf : Bool → ℂ
  | false => 1
  | true => -1

def phaseOf : Bool → ℂ
  | false => 1
  | true => -Complex.I

theorem next_phase (b : Bool) :
    Complex.I * signOf b * phaseOf (!b) = phaseOf b := by
  cases b <;> simp [signOf,phaseOf]

omit [NeZero n] in
theorem next_parity {a : Bra (Slot n)} {b : Bool}
    (ha : parity a = signOf b • a) (f : Test (Slot n)) :
    parity (centered charge f a) = signOf (!b) • centered charge f a := by
  rw [parity_centered,ha,map_smul]
  cases b <;> simp [signOf]

theorem phase_original {a : Bra (Slot n)} {b : Bool}
    (ha : parity a = signOf b • a) :
    original U a = phaseOf b * original U a := by
  cases b with
  | false => rw [phaseOf,one_mul]
  | true =>
    rw [signOf,neg_one_smul] at ha
    rw [original_odd U ha,mul_zero]

#print axioms XuGap.OriginalMeasure.Occupied.original_parity
#print axioms XuGap.OriginalMeasure.Occupied.original_odd
#print axioms XuGap.OriginalMeasure.Occupied.next_phase
#print axioms XuGap.OriginalMeasure.Occupied.next_parity
#print axioms XuGap.OriginalMeasure.Occupied.phase_original

end XuGap.OriginalMeasure.Occupied
