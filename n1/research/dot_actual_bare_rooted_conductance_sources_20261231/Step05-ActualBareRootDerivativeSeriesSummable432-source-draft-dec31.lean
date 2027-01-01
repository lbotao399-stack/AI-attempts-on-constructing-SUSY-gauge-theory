import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! Quantitative root conductance derivative outer-series majorant.
Original grouped bare powers: one Δ and at most R additional
differentiated factors, strict q for every other D. Finite r<k.
This is only a numerical geometric supplier for actual structural
path prices; actual measured derivative and labels are separate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators

theorem actualStruckPowerMajor432 (q:ℝ)(hq0:0<q)(hq1:q<1)(n R:ℕ):
    q^(n-R)≤q^n/q^R:=by
  apply (le_div_iff₀ (pow_pos hq0 _)).mpr
  rw [←pow_add]
  by_cases h:n≤R
  · rw [Nat.sub_eq_zero_of_le h,zero_add,show R=n+(R-n) by omega,pow_add]
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hq0.le hq1.le) (pow_nonneg hq0.le _)).trans_eq (mul_one _)
  · rw [show n-R+R=n by omega]

theorem actualShiftedPolynomialGeometricSummable432 (q:ℝ)(hq0:0<q)(hq1:q<1)(R:ℕ):
    Summable (fun n:ℕ=>((n:ℝ)+1)^R*q^n):=by
  have hg:=summable_pow_mul_geometric_of_norm_lt_one R
    (r:=q) (by simpa [Real.norm_of_nonneg hq0.le] using hq1)
  have hs:Summable (fun n:ℕ=>((n:ℝ)+1)^R*q^(n+1)):=by
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr hg
  convert hs.mul_right q⁻¹ using 1
  funext n
  rw [pow_succ]
  field_simp

theorem actualBareRootDerivativeSeriesSummable432 (q:ℝ)(hq0:0<q)(hq1:q<1)(R r:ℕ):
    Summable (fun n:ℕ=>((1+n+r:ℕ):ℝ)^(R+1)*q^(n-(R+1))):=by
  let C:ℝ:=((1+r:ℕ):ℝ)^(R+1)/q^(R+1)
  have hs:=actualShiftedPolynomialGeometricSummable432 q hq0 hq1 (R+1)
  apply Summable.of_nonneg_of_le (f:=fun n=>C*(((n:ℝ)+1)^(R+1)*q^n))
  · intro n;positivity
  · intro n
    have h1:((1+n+r:ℕ):ℝ)≤((1+r:ℕ):ℝ)*((n:ℝ)+1):=by push_cast;nlinarith
    have h2:=pow_le_pow_left₀ (show 0≤((1+n+r:ℕ):ℝ) by positivity) h1 (R+1)
    have h3:=actualStruckPowerMajor432 q hq0 hq1 n (R+1)
    calc
      _≤(((1+r:ℕ):ℝ)*((n:ℝ)+1))^(R+1)*(q^n/q^(R+1)):=
        mul_le_mul h2 h3 (pow_nonneg hq0.le _) (by positivity)
      _=_:=by unfold C;rw [mul_pow];ring
  · exact hs.mul_left C

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualBareRootDerivativeSeriesSummable432
