import XuGap.OriginalShortLocalTraceDiff851
namespace XuGap.NativeSchwartz
noncomputable section
open Matrix
open scoped BigOperators Matrix
variable {I:Type*}[Fintype I][DecidableEq I]
def originalShortTraceLogTerm851 (E:Matrix I I ℂ)(n:ℕ):ℂ :=
  (-1:ℂ)^n*Matrix.trace (E^(n+1)) / ((n+1:ℕ):ℂ)
/-- The entire complex relative log correction, not either full
extensive log, obeys the local frame perturbation estimate. Both
original compressed analytic wave maps use their own real reference
at z=0, then their normalized perturbations act on the same target. -/
theorem originalShortLocalWaveLog851
    (E F:Matrix I I ℂ)(r:ℝ)(hr:0≤r)(hr1:r<1)
    (hE:∀ i,∑ j,‖E i j‖≤r)
    (hFr:∀ i,∑ j,‖F i j‖≤r)(hFc:∀ j,∑ i,‖F i j‖≤r):
    ‖(∑' n,originalShortTraceLogTerm851 E n)-
       (∑' n,originalShortTraceLogTerm851 F n)‖≤
        originalShortEntryTotal851 (E-F)/(1-r):=by
  have hsE:Summable (originalShortTraceLogTerm851 E):=
    (originalShortLocalTraceSeries851 E r hr hr1 hE).1
  have hsF:Summable (originalShortTraceLogTerm851 F):=
    (originalShortLocalTraceSeries851 F r hr hr1 hFr).1
  let t:=fun n=>originalShortTraceLogTerm851 E n-originalShortTraceLogTerm851 F n
  let b:=originalShortEntryTotal851 (E-F)
  have ht:Summable t:=hsE.sub hsF
  have hs:Summable (fun n:ℕ=>b*r^n):=(summable_geometric_of_lt_one hr hr1).mul_left b
  have hdom(n:ℕ):‖t n‖≤b*r^n:=by
    have hn:0<((n+1:ℕ):ℝ):=by positivity
    have hpow:=originalShortLocalPowerDiff851 E F r hr hE hFc n
    have htrace:=originalShortTraceEntry851 (E^(n+1)-F^(n+1))
    have hh:t n=(-1:ℂ)^n*Matrix.trace (E^(n+1)-F^(n+1))/((n+1:ℕ):ℂ):=by
      unfold t originalShortTraceLogTerm851
      rw [Matrix.trace_sub,mul_sub,sub_div]
    rw [hh]
    simp only [norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_natCast]
    apply (div_le_iff₀ hn).2
    calc
      _≤originalShortEntryTotal851 (E^(n+1)-F^(n+1)):=htrace
      _≤_:=by convert hpow using 1; push_cast; ring
  rw [←hsE.tsum_sub hsF]
  calc
    _≤∑' n,‖t n‖:=norm_tsum_le_tsum_norm ht.norm
    _≤∑' n,b*r^n:=ht.norm.tsum_le_tsum hdom hs
    _=_:=by rw [tsum_mul_left,tsum_geometric_of_lt_one hr hr1,div_eq_mul_inv]
#print axioms originalShortLocalWaveLog851
end
end XuGap.NativeSchwartz
