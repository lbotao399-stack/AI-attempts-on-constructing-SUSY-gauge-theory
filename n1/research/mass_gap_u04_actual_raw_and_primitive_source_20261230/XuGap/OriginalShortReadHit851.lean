import XuGap.OriginalShortLocalEntry851
import Mathlib.Analysis.SpecialFunctions.Exp
namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators
variable {I J T B:Type*}[Fintype I][Fintype J][Fintype T]
/-- Literal connected read occurrences: a term reading the changed
link b must have its first endpoint within its complete recorded
length. Sum only such terms, retaining original row reserve. -/
theorem originalShortReadHit851
    (K:I→J→T→ℂ)(d:I→J→T→ℝ)(ρ:ℝ)(hρ:0≤ρ)(C V:ℝ)(hC:0≤C)
    (hit:I→J→T→B→Bool)(dist:I→B→ℝ)
    (hLen:∀ i j t b,hit i j t b=true→dist i b≤d i j t)
    (hRow:∀ i,∑ j,∑ t,‖K i j t‖*Real.exp (ρ*d i j t)≤C)
    (hSite:∀ b,∑ i,Real.exp (-ρ*dist i b)≤V)(b:B):
    originalShortEntryTotal851 (fun i j=>∑ t,if hit i j t b then K i j t else 0)≤C*V:=by
  have hOne (i:I)(j:J)(t:T):
      ‖if hit i j t b then K i j t else 0‖≤
      (‖K i j t‖*Real.exp (ρ*d i j t))*Real.exp (-ρ*dist i b):=by
    by_cases h:hit i j t b=true
    · simp only [h,if_true]
      rw [mul_assoc,←Real.exp_add]
      have hh:0≤ρ*d i j t + -ρ*dist i b:=by
        have :=mul_le_mul_of_nonneg_left (hLen i j t b h) hρ
        linarith
      have he:1≤Real.exp (ρ*d i j t + -ρ*dist i b):=by
        simpa using (Real.exp_le_exp.mpr hh)
      simpa using mul_le_mul_of_nonneg_left he (norm_nonneg (K i j t))
    · simp [h]
      positivity
  unfold originalShortEntryTotal851
  calc
    _≤∑ i,∑ j,∑ t,‖if hit i j t b then K i j t else 0‖:=by
      exact Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>norm_sum_le _ _
    _≤∑ i,∑ j,∑ t,(‖K i j t‖*Real.exp (ρ*d i j t))*Real.exp (-ρ*dist i b):=
      Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>Finset.sum_le_sum fun t _=>hOne i j t
    _=∑ i,(∑ j,∑ t,‖K i j t‖*Real.exp (ρ*d i j t))*Real.exp (-ρ*dist i b):=by
      simp_rw [Finset.sum_mul]
    _≤∑ i,C*Real.exp (-ρ*dist i b):=
      Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_right (hRow i) (Real.exp_nonneg _)
    _≤_ :=by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hSite b) hC
#print axioms originalShortReadHit851
end
end XuGap.NativeSchwartz
