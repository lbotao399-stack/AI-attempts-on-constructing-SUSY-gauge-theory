import ActualOldNativeInputCarryBasePrice432
import Mathlib.Tactic.FieldSimp

/-! Actual original false selector gives a genuine large-chord witness;
the unretained carry has only its clamped first physical component.
This is the crude complement of the weak selected branch. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualSixPhysicalRows851 XuGap.ActualPhysicalRowsBuild851
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualPhysicalRowPriceBinding851
open scoped Matrix BigOperators
variable {F B C K:Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
  [DecidableEq F] [DecidableEq C]
variable {n m:ℕ} [NeZero n] [NeZero m]

theorem actualOldNativeClampRadius432 (t r:ℝ)(ht:0≤t)(hr:0≤r):
    0≤clamp t r ∧ clamp t r*r≤t := by
  by_cases hz:r=0
  · simp [clamp,hz,ht]
  have hp:0<r:=lt_of_le_of_ne hr (Ne.symm hz)
  by_cases hrt:r≤t
  · have hd:1≤t/r:=(le_div_iff₀ hp).mpr (by simpa using hrt)
    simp [clamp,hz,min_eq_left hd,hrt]
  · have hd:t/r≤1:=(div_le_iff₀ hp).mpr (by simpa using le_of_lt (lt_of_not_ge hrt))
    simp [clamp,hz,min_eq_right hd,div_nonneg ht hr,hz]

theorem actualOldNativeInputCarryFirstAbs432
    (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (ht:0≤X.tc)(q:C)(a:Fin 3):
    |carry X.eval (q,0,a)|≤Real.sqrt X.cdc*X.tc := by
  change |clamp X.tc (chord (X.coarseGroup q)) *
      (Real.sqrt X.cdc*curvature (X.coarseGroup q) a)|≤Real.sqrt X.cdc*X.tc
  have hcl:=actualOldNativeClampRadius432 X.tc (chord (X.coarseGroup q)) ht (Real.sqrt_nonneg _)
  rw [abs_mul,abs_of_nonneg hcl.1,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _≤clamp X.tc (chord (X.coarseGroup q))*(Real.sqrt X.cdc*chord (X.coarseGroup q)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (curvatureAbs (X.coarseGroup q) a)
        (Real.sqrt_nonneg _)) hcl.1
    _=Real.sqrt X.cdc*(clamp X.tc (chord (X.coarseGroup q))*chord (X.coarseGroup q)):=by ring
    _≤_:=mul_le_mul_of_nonneg_left hcl.2 (Real.sqrt_nonneg _)

theorem actualOldNativeInputUnretainedCarryL1432
    (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (ht:0≤X.tc)(q:C)(hm:X.eval.maskc q=false):
    (∑i:Fin 2,∑a:Fin 3,|carry X.eval (q,i,a)|)≤3*Real.sqrt X.cdc*X.tc := by
  rw [Fin.sum_univ_two]
  have hz : (∑a:Fin 3,|carry X.eval (q,1,a)|)=0 := by
    simp [carry,coarseCarry,hm]
  rw [hz,add_zero]
  calc
    _≤∑a:Fin 3, Real.sqrt X.cdc*X.tc :=
      Finset.sum_le_sum fun a _=>actualOldNativeInputCarryFirstAbs432 X ht q a
    _=_:=by simp; ring

theorem actualOldNativeInputUnretainedWitness432
    (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (q:C)(hm:X.eval.maskc q=false):
    ∃p:C,X.tc*Real.exp (X.dc q p/X.rsel)<chord (X.coarseGroup p) := by
  classical
  by_contra hn
  push_neg at hn
  have htrue : retained X.tc X.rsel X.dc (fun p:C=>chord (X.coarseGroup p)) q=true :=
    (retained_iff _ _ _ _ _).mpr hn
  change retained X.tc X.rsel X.dc (fun p:C=>chord (X.coarseGroup p)) q=false at hm
  rw [htrue] at hm
  contradiction

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeInputUnretainedCarryL1432
#print axioms Step17Source.Occupied.Marked.actualOldNativeInputUnretainedWitness432
