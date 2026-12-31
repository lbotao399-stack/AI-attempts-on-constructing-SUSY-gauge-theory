import TargetChargedProduct.Normalize
import TargetChargedProduct.Exchange

/-! A sharpness example with an exact scalar telescoping law and bounded exchange eigenvalues. -/

namespace TargetReconstruction.ShortTest.Charged
open MeasureTheory Filter Paper
open scoped Topology ComplexConjugate
noncomputable section

def price (n : ℕ) : ℝ := 4 + n
def growthFactor (n : ℕ) : ℝ := price (n+1) / price n

theorem price_pos (n : ℕ) : 0 < price n := by unfold price; positivity

theorem price_limit : Tendsto price atTop atTop :=
  tendsto_atTop_add_const_left _ 4 tendsto_natCast_atTop_atTop

theorem plus_pos (n : ℕ) : 0 < growthFactor n :=
  div_pos (price_pos _) (price_pos _)

def plusEntry (i : ℕ) : ℝ := (growthFactor i + 1) / 2
def offEntry (i : ℕ) : ℝ := (growthFactor i - 1) / 2
def exampleBlock (i : ℕ) : Plane := exchange (plusEntry i) (offEntry i)

theorem plus_value (n : ℕ) : plusEntry n + offEntry n = growthFactor n := by
  rw [plusEntry,offEntry]
  ring

theorem minus_value (n : ℕ) : plusEntry n - offEntry n = 1 := by
  rw [plusEntry,offEntry]
  ring

theorem allowed (n : ℕ) :
    plusEntry n + offEntry n ∈ Set.Icc (3/4:ℝ) (5/4) ∧
    plusEntry n - offEntry n ∈ Set.Icc (3/4:ℝ) (5/4) := by
  rw [plus_value,minus_value]
  refine ⟨⟨(le_div_iff₀ (price_pos n)).mpr ?_, (div_le_iff₀ (price_pos n)).mpr ?_⟩,
    by norm_num⟩ <;> unfold price <;> push_cast <;> linarith [Nat.cast_nonneg (α := ℝ) n]

theorem telescoping {i n : ℕ} (e : i ≤ n) :
    ∏ k ∈ Finset.Ico i n, growthFactor k = price n / price i := by
  induction n, e using Nat.le_induction with
  | base => simp [(price_pos i).ne']
  | succ n h ih =>
    rw [Finset.prod_Ico_succ_top h,ih,growthFactor]
    field_simp [(price_pos n).ne']

theorem zero_drift (u : Interval) : drift price (plusEntry+offEntry) u = 0 := by
  have h : plusEntry + offEntry = growthFactor := funext plus_value
  rw [h,drift,← Real.log_prod (fun i _ => (plus_pos i).ne'),telescoping u.ordered,sub_self]

theorem example_det (i : ℕ) : (exampleBlock i).det = (growthFactor i : ℂ) := by
  rw [exampleBlock,det_exchange,plus_value,minus_value,mul_one]

end
end TargetReconstruction.ShortTest.Charged
