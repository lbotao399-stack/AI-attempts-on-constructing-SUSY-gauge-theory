import XuGap.OriginalShortLocalEntry851
import Mathlib.Analysis.SpecificLimits.Normed
namespace XuGap.NativeSchwartz
noncomputable section
open Matrix
open scoped BigOperators Matrix
variable {I:Type*}[Fintype I][DecidableEq I]
/-- The same literal ordered local perturbation E appears in every
power, but its total-entry price is used once; all remaining factors
cost the uniform small row sum. -/
theorem originalShortLocalPowerEntry851
    (E:Matrix I I ℂ)(r:ℝ)(hr:0≤r)
    (h:∀ i,∑ j,‖E i j‖≤r)(n:ℕ):
    originalShortEntryTotal851 (E^(n+1))≤originalShortEntryTotal851 E*r^n:=by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      calc
        _≤originalShortEntryTotal851 (E^(n+1))*r:=originalShortEntryTotal_mulRight851 _ E r h
        _≤(originalShortEntryTotal851 E*r^n)*r:=mul_le_mul_of_nonneg_right ih hr
        _=_:=by rw [pow_succ,mul_assoc]
omit [DecidableEq I] in
theorem originalShortTraceEntry851 (E:Matrix I I ℂ):
    ‖Matrix.trace E‖≤originalShortEntryTotal851 E:=by
  unfold Matrix.trace originalShortEntryTotal851
  calc
    _≤∑ i,‖E i i‖:=norm_sum_le _ _
    _≤_:=Finset.sum_le_sum fun i _=>Finset.single_le_sum (f:=fun j=>‖E i j‖)
       (fun _ _=>norm_nonneg _) (Finset.mem_univ i)
/-- Original logarithm series on the fixed compressed complex chart.
No complex positivity or square-root choice is inferred. -/
theorem originalShortLocalTraceSeries851
    (E:Matrix I I ℂ)(r:ℝ)(hr:0≤r)(hr1:r<1)
    (h:∀ i,∑ j,‖E i j‖≤r):
    let t:=fun n:ℕ=>(-1:ℂ)^n*Matrix.trace (E^(n+1)) / ((n+1:ℕ):ℂ)
    Summable t ∧ ‖∑' n,t n‖≤originalShortEntryTotal851 E/(1-r):=by
  let t:=fun n:ℕ=>(-1:ℂ)^n*Matrix.trace (E^(n+1)) / ((n+1:ℕ):ℂ)
  let b:=originalShortEntryTotal851 E
  have hs:Summable (fun n:ℕ=>b*r^n):=(summable_geometric_of_lt_one hr hr1).mul_left b
  have hdom (n:ℕ):‖t n‖≤b*r^n:=by
    have hc:1≤(n+1:ℕ):=Nat.succ_le_succ (Nat.zero_le _)
    calc
      _=‖Matrix.trace (E^(n+1))‖ / ((n+1:ℕ):ℝ):=by simp only [t,norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_natCast]
      _≤‖Matrix.trace (E^(n+1))‖:=by
         apply div_le_self (norm_nonneg _)
         exact_mod_cast hc
      _≤originalShortEntryTotal851 (E^(n+1)):=originalShortTraceEntry851 _
      _≤_:=originalShortLocalPowerEntry851 E r hr h n
  have ht:Summable t:=Summable.of_norm_bounded (fun n=>b*r^n) hs hdom
  refine ⟨ht,?_⟩
  calc
    _≤∑' n,‖t n‖:=norm_tsum_le_tsum_norm ht.norm
    _≤∑' n,b*r^n:=ht.norm.tsum_le_tsum hdom hs
    _=_:=by rw [tsum_mul_left,tsum_geometric_of_lt_one hr hr1,div_eq_mul_inv]
#print axioms originalShortLocalPowerEntry851
#print axioms originalShortTraceEntry851
#print axioms originalShortLocalTraceSeries851
end
end XuGap.NativeSchwartz
