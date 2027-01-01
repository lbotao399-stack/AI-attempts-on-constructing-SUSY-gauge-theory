import ActualPortPairedHeatScalar432
import ActualPortHeatCFCPairRoster432
/-! The actual paired thermal spectral scalar equals the same
trace-logcosh weight. The only volume multiplier is 2^#pairs;
trace H=0 uses the actual Wilson trace proof, not a shifted vacuum. -/
namespace Paper
open YM YM.CF Matrix Finset
noncomputable section
set_option maxHeartbeats 950000
variable {n ι:Type*}[Fintype n][LinearOrder n][Nonempty n][Fintype ι]
theorem actualPortHeatPairedScalarWeight432(H:Op n)(lam:ι→ℝ)(P:ι→Op n)
    (hCFC:∀f:ℝ→ℝ,cfc f H=∑i,(f (lam i):ℂ) • P i)
    (hP:∀i,trace (P i)=2)(hH:IsSelfAdjoint H)(htr:trace H=0)(s:ℝ):
    (∏i:ι,(1+Real.exp (2*(s*lam i))))=
      2^(Fintype.card ι)*Real.exp ((trace (cfc (fun x:ℝ=>Real.log (Real.cosh (s*x))) H)).re/2):=by
  have hTrace:∀f:ℝ→ℝ,trace (cfc f H)=2*∑i,(f (lam i):ℂ):=by
    intro f
    rw [hCFC,Matrix.trace_sum]
    simp_rw [Matrix.trace_smul,hP,smul_eq_mul,mul_comm (_:ℂ) 2]
    rw [Finset.mul_sum]
  have hsum:∑i,lam i=0:=by
    have hh:=hTrace (fun x:ℝ=>x)
    change trace (cfc id H)=2*∑i,(lam i:ℂ) at hh
    rw [cfc_id ℝ H,htr] at hh
    have he:∑i,(lam i:ℂ)=0:=(mul_eq_zero.mp hh.symm).resolve_left (by norm_num)
    exact_mod_cast he
  rw [actualPortPairedHeatTraceZeroScalar432 s lam hsum]
  congr 2
  rw [hTrace]
  simp [Complex.mul_re,Complex.re_sum]
end
end Paper
#print axioms Paper.actualPortHeatPairedScalarWeight432
