import Step05ActualBareRootDerivativeSeriesSummable432
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! Exact scalar sum of the actual H / D / T struck-position
majorants. Root anchor, actual region and physical conductance
appear in the separate finite actual source; this only evaluates
its genuine geometric series. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators

theorem actualBareStruckDCountEq432 (q:ℝ)(hq:0<q)(n:ℕ):
    (n:ℝ)*q^(n-1)=q⁻¹*((n:ℝ)*q^n):=by
  cases n with
  | zero=>simp
  | succ n=>
    rw [Nat.succ_sub_one,pow_succ]
    field_simp

theorem actualBareStruckDCountSummable432 (q:ℝ)(hq:0<q)(hq1:q<1):
    Summable (fun n:ℕ=>(n:ℝ)*q^(n-1)):=by
  have h:=summable_pow_mul_geometric_of_norm_lt_one 1
    (r:=q) (by simpa [Real.norm_of_nonneg hq.le] using hq1)
  have h':Summable (fun n:ℕ=>(n:ℝ)*q^n):=by simpa using h
  simpa only [actualBareStruckDCountEq432 q hq] using h'.mul_left q⁻¹

theorem actualBareStruckDCountTsum432 (q:ℝ)(hq:0<q)(hq1:q<1):
    (∑'n:ℕ,(n:ℝ)*q^(n-1))=(1-q)⁻¹^2:=by
  simp_rw [actualBareStruckDCountEq432 q hq]
  rw [tsum_mul_left,tsum_coe_mul_geometric_of_norm_lt_one
    (by simpa [Real.norm_of_nonneg hq.le] using hq1)]
  field_simp [ne_of_gt hq,ne_of_gt (sub_pos.mpr hq1)]

def actualBareRootConductanceFixedMajor432 (H q T dH dD dT B ε:ℝ)(n r:ℕ):ℝ:=
  (2*B/32)*ε*(dH*q^n*T^r+
    H*dD*(n:ℝ)*q^(n-1)*T^r+
    H*dT*q^n*(r:ℝ)*T^(r-1))

theorem actualBareRootConductanceFixedMajorTsum432
    (H q T dH dD dT B ε:ℝ)(r:ℕ)(hq:0<q)(hq1:q<1):
    (∑'n:ℕ,actualBareRootConductanceFixedMajor432 H q T dH dD dT B ε n r)=
      (2*B/32)*ε*(dH*T^r/(1-q)+H*dD*T^r/(1-q)^2+
        H*dT*(r:ℝ)*T^(r-1)/(1-q)):=by
  have hg:Summable (fun n:ℕ=>q^n):=
    summable_geometric_of_norm_lt_one (by simpa [Real.norm_of_nonneg hq.le] using hq1)
  have hd:=actualBareStruckDCountSummable432 q hq hq1
  let A:=dH*T^r
  let C:=H*dD*T^r
  let E:=H*dT*(r:ℝ)*T^(r-1)
  have he:∀n:ℕ,actualBareRootConductanceFixedMajor432 H q T dH dD dT B ε n r=
      ((2*B/32)*ε)*(A*q^n+C*((n:ℝ)*q^(n-1))+E*q^n):=by
    intro n;unfold actualBareRootConductanceFixedMajor432 A C E;ring
  simp_rw [he]
  rw [tsum_mul_left]
  rw [((hg.mul_left A).add (hd.mul_left C)).tsum_add (hg.mul_left E),
    (hg.mul_left A).tsum_add (hd.mul_left C)]
  simp_rw [tsum_mul_left,tsum_geometric_of_lt_one hq.le hq1,actualBareStruckDCountTsum432 q hq hq1]
  unfold A C E
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualBareRootConductanceFixedMajorTsum432
