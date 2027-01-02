import Su2Construction.TimeData

/-! The integer winding number, including negative and multiple wraps. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000

open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied

variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}

open Torus
variable {n k : ℕ} [NeZero n]

namespace Torus

theorem cls_value (d : ℤ) : ((cls n d).val : ℤ) = d % n := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.2 (NeZero.ne n)))

theorem cls_add (s t : ℤ) : cls n (s+t) = cls n s + cls n t := by
  apply Fin.ext
  refine (Nat.cast_inj (R:=ℤ)).mp ?_
  rw [cls_value,Fin.val_add,Int.natCast_mod,Int.natCast_add,cls_value,cls_value,Int.add_emod]

theorem cls_zero : cls n 0 = 0 := by apply Fin.ext; simp [cls]

theorem cls_neg (d : ℤ) : cls n (-d) = -cls n d := by
  apply eq_neg_of_add_eq_zero_left
  rw [← cls_add,neg_add_cancel,cls_zero]

theorem cls_period : cls n (n : ℤ) = 0 := by apply Fin.ext; simp [cls]

theorem cls_one : cls n 1 = 1 := by
  apply Fin.ext
  refine (Nat.cast_inj (R:=ℤ)).mp ?_
  rw [cls_value,Fin.val_one',Int.natCast_mod,Int.natCast_one]

theorem wraps_add (s t : ℤ) (c : Fin n) :
    wraps n (s+t) c = wraps n s c + wraps n t (c + cls n s) := by
  let x := c + cls n s
  refine wraps_unique (r := (x + cls n t).val) ?_ (by positivity) (Int.ofNat_lt.mpr (Fin.isLt _))
  rw [add_cls,show (x.val:ℤ) = _ from add_cls s c]
  ring

theorem turn_zero (c : Fin n) : turnSign n 0 c = 1 := by
  have h : wraps n 0 c = 0 := wraps_unique (r := (c.val:ℤ)) (by ring) (by positivity) (by omega)
  simp [turnSign,h]

theorem turn_period (c : Fin n) : turnSign n n c = -1 := by
  have h : wraps n n c = 1 := wraps_unique (r := (c.val:ℤ)) (by ring) (by positivity) (by omega)
  simp [turnSign,h]

theorem turn_add (s t : ℤ) (c : Fin n) :
    turnSign n (s+t) c = turnSign n s c * turnSign n t (c + cls n s) := by
  unfold turnSign
  simp only [wraps_add,Int.even_add]
  by_cases a : Even (wraps n s c) <;> by_cases b : Even (wraps n t (c + cls n s)) <;>
    simp [a,b]

omit [NeZero n] in
theorem val_negative (c : Fin n) :
    ((-c).val:ℤ) = n * (if c.val = 0 then (0:ℤ) else 1) - c.val := by
  by_cases h : c.val = 0
  · simp [Fin.neg_def,h]
  · rw [if_neg h,Fin.neg_def]
    simp only [Nat.mod_eq_of_lt (show n - c.val < n by omega),mul_one]
    omega

theorem wraps_negate (s : ℤ) (c : Fin n) :
    wraps n (-s) (-c) =
      (if c.val = 0 then (0:ℤ) else 1) - (if (c + cls n s).val = 0 then 0 else 1) -
        wraps n s c := by
  refine wraps_unique (r := (-(c + cls n s)).val) ?_ (by positivity) (Int.ofNat_lt.mpr (Fin.isLt _))
  rw [val_negative,val_negative,add_cls]
  ring

theorem turn_mirror (s : ℤ) (c : Fin n) :
    turnSign n s c * (if (c + cls n s).val = 0 then (-1:ℂ) else 1) =
      (if c.val = 0 then (-1:ℂ) else 1) * turnSign n (-s) (-c) := by
  unfold turnSign
  simp only [wraps_negate,Int.even_sub]
  by_cases a : c.val = 0 <;> by_cases b : (c + cls n s).val = 0 <;>
    by_cases h : Even (wraps n s c) <;> simp [a,b,h]

theorem time_sgn (s : ℤ) (x : Site n) :
    (timeMove s).sgn x = turnSign n s (coord x 3) := by
  rw [timeMove,translate_sgn,Finset.prod_eq_single_of_mem (3 : Fin 4) (Finset.mem_univ _)]
  · simp [timeVector]
  · intro i _ hi
    simp only [timeVector,if_neg hi,turn_zero]

theorem time_site (s : ℤ) (x : Site n) :
    (timeMove s).site x = (x.1,x.2.1,x.2.2.1,x.2.2.2 + cls n s) := by
  apply site_ext
  intro i
  change coord (shiftSite (timeVector s) x) i = _
  rw [coord_shift]
  fin_cases i <;> simp [timeVector,coord,cls_zero]

end Torus
end XuGap.Su2Construction
end
