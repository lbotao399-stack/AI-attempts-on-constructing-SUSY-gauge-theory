import XuGap.FreeShifts
import XuGap.ActualU2APShiftPower

/-! Exact signed unit-link shift action on the original native
all-four-AP torus. No replacement periodic Fourier grid; the
zero-momentum jet is understood on the lifted analytic symbol,
not at an AP mesh point. -/
noncomputable section
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]

/-- Actual native coordinate representatives in the original
Site tuple, with the same spin/color fiber at every site. -/
def actualOldAPSitePhase (q:Fin 4→ℂ)(x:Site n):ℂ :=
  q 0^x.1.val*q 1^x.2.1.val*q 2^x.2.2.1.val*q 3^x.2.2.2.val

def actualOldAPMode (q:Fin 4→ℂ)(v:Fin 4×Fin 3→ℂ)(i:Slot n):ℂ :=
  actualOldAPSitePhase q i.1*v i.2

theorem actualOldAPAxisAdvance (hn:1<n)(q:ℂ)(hq:q^n= -1)(k:Fin n):
    (if k.val+1=n then (-1:ℂ) else 1)*q^((k+1:Fin n).val)=q^k.val*q:=by
  have h1:(1:Fin n).val=1:=by simp [Fin.val_natCast,Nat.mod_eq_of_lt hn]
  rw [Fin.val_add,h1,←pow_succ]
  by_cases h:k.val+1=n
  · rw [if_pos h,h,Nat.mod_self,pow_zero,mul_one,hq]
  · rw [if_neg h,Nat.mod_eq_of_lt (show k.val+1<n by omega),one_mul]

/-- The exact native AP sign arises from traversing the stored
boundary link; one factor of q and NO extra spin sign remains. -/
theorem actualOldAPSitePhaseAdvance (hn:1<n)
    (q:Fin 4→ℂ)(hq:∀μ,q μ^n= -1)(x:Site n)(μ:Fin 4):
    spinSeam x μ*actualOldAPSitePhase q (advance x μ)=
      q μ*actualOldAPSitePhase q x:=by
  fin_cases μ
  · change (if x.1.val+1=n then (-1:ℂ) else 1)*(q 0^((x.1+1:Fin n).val)*q 1^x.2.1.val*q 2^x.2.2.1.val*q 3^x.2.2.2.val)=q 0*(q 0^x.1.val*q 1^x.2.1.val*q 2^x.2.2.1.val*q 3^x.2.2.2.val)
    calc
      _ = ((if x.1.val+1=n then (-1:ℂ) else 1)*q 0^((x.1+1:Fin n).val))*(q 1^x.2.1.val*q 2^x.2.2.1.val*q 3^x.2.2.2.val) := by ring
      _ = _ := by rw [actualOldAPAxisAdvance hn (q 0) (hq 0) x.1] <;> ring
  · change (if x.2.1.val+1=n then (-1:ℂ) else 1)*(q 0^x.1.val*q 1^((x.2.1+1:Fin n).val)*q 2^x.2.2.1.val*q 3^x.2.2.2.val)=q 1*(q 0^x.1.val*q 1^x.2.1.val*q 2^x.2.2.1.val*q 3^x.2.2.2.val)
    calc
      _ = ((if x.2.1.val+1=n then (-1:ℂ) else 1)*q 1^((x.2.1+1:Fin n).val))*(q 0^x.1.val*q 2^x.2.2.1.val*q 3^x.2.2.2.val) := by ring
      _ = _ := by rw [actualOldAPAxisAdvance hn (q 1) (hq 1) x.2.1]; ring
  · change (if x.2.2.1.val+1=n then (-1:ℂ) else 1)*(q 0^x.1.val*q 1^x.2.1.val*q 2^((x.2.2.1+1:Fin n).val)*q 3^x.2.2.2.val)=q 2*(q 0^x.1.val*q 1^x.2.1.val*q 2^x.2.2.1.val*q 3^x.2.2.2.val)
    calc
      _ = ((if x.2.2.1.val+1=n then (-1:ℂ) else 1)*q 2^((x.2.2.1+1:Fin n).val))*(q 0^x.1.val*q 1^x.2.1.val*q 3^x.2.2.2.val) := by ring
      _ = _ := by rw [actualOldAPAxisAdvance hn (q 2) (hq 2) x.2.2.1]; ring
  · change (if x.2.2.2.val+1=n then (-1:ℂ) else 1)*(q 0^x.1.val*q 1^x.2.1.val*q 2^x.2.2.1.val*q 3^((x.2.2.2+1:Fin n).val))=q 3*(q 0^x.1.val*q 1^x.2.1.val*q 2^x.2.2.1.val*q 3^x.2.2.2.val)
    calc
      _ = ((if x.2.2.2.val+1=n then (-1:ℂ) else 1)*q 3^((x.2.2.2+1:Fin n).val))*(q 0^x.1.val*q 1^x.2.1.val*q 2^x.2.2.1.val) := by ring
      _ = _ := by rw [actualOldAPAxisAdvance hn (q 3) (hq 3) x.2.2.2]; ring


/-- Actual native unit-link shift (not abstract Fourier
multiplication) on the full original spin/color mode. -/
theorem actualOldAPModeShift (hn:1<n)
    (q:Fin 4→ℂ)(hq:∀μ,q μ^n= -1)(v:Fin 4×Fin 3→ℂ)(μ:Fin 4):
    shift (1:Config n) μ *ᵥ actualOldAPMode q v = q μ • actualOldAPMode q v:=by
  funext i
  change (freeShift n μ *ᵥ actualOldAPMode q v) i =
    q μ*actualOldAPMode q v i
  rw [flat_shift]
  change spinSeam i.1 μ*(actualOldAPSitePhase q (advance i.1 μ)*v i.2)=
    q μ*(actualOldAPSitePhase q i.1*v i.2)
  rw [←mul_assoc,actualOldAPSitePhaseAdvance hn q hq,mul_assoc]

end XuGap.ActualMicroscopicRowsU01
#print axioms XuGap.ActualMicroscopicRowsU01.actualOldAPModeShift
