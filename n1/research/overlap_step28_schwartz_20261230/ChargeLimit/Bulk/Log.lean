import ChargeLimit.Bulk.Lower
import ChargeLimit.Bulk.Upper
import ChargeLimit.PressurePartition

/-! Convert both pressure estimates to a common logarithmic scale without discarding the finite-volume logarithms. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Minor (fermionic bosonic loss)
open Force (action faces)
variable {N : ℕ+} {β r t d A B K C z a b q : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)}

def bulkTerm (N : ℕ+) (β : ℝ) := (count N : ℝ) * (96*β - 72*Real.log β)

lemma radius (hd : 0 < d) (hb : 1 ≤ β) (h : (d⁻¹)^2 ≤ β) :
    ∃ r : ℝ, 0 < r ∧ β*r^2 = 1 ∧ r ≤ d ∧ Real.log r = -Real.log β/2 := by
  have hp := zero_lt_one.trans_le hb
  let r := (Real.sqrt β)⁻¹
  have ht := Real.le_sqrt (by positivity : 0 ≤ d⁻¹) hp.le
  have hh : d⁻¹ ≤ Real.sqrt β := ht.mpr h
  refine ⟨r,by unfold r; positivity,?_,?_,?_⟩
  · unfold r
    rw [inv_pow,Real.sq_sqrt hp.le,mul_inv_cancel₀ hp.ne']
  · simpa [r] using one_div_le_one_div_of_le (by positivity : 0 < d⁻¹) hh
  unfold r
  rw [Real.log_inv,Real.log_sqrt hp.le]
  ring

lemma field_log (N : ℕ+) (β : ℝ) :
    Real.log (fieldFactor N β) = 96*β*(count N:ℝ) := by
  rw [fieldFactor,Real.log_exp,face_count,Nat.cast_mul,Nat.cast_ofNat]
  ring

lemma core_log (N : ℕ+) (ha : 0 < A) (hr : 0 < r) (he : Real.log r = -Real.log β/2) :
    Real.log (fieldFactor N β * (A*r^144)^count N) =
      bulkTerm N β + Real.log A * count N := by
  rw [Real.log_mul (factor_pos N β).ne' (by positivity),field_log,Real.log_pow,
    Real.log_mul ha.ne' (by positivity),Real.log_pow,he,bulkTerm]
  push_cast
  ring

end ChargeLimit.Bulk
