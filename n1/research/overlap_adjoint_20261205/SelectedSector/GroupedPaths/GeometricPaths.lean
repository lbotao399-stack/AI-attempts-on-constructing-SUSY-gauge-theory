import GroupedPaths.CompleteSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-! The complete Neumann remainder is itself a matrix of paths. The first index is the excess number of defect insertions. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open scoped Matrix
variable {Ω n : Type} {α : ℝ} [Fintype n] [DecidableEq n]
    (E : Paths Ω α n n) {q : ℝ} (hq : 0 ≤ q) (lt : q < 1) (hE : E.both q)

def Paths.power : ℕ → Paths Ω α n n
  | 0 => Paths.unit
  | j+1 => E.mul (Paths.power j)

theorem Paths.power_read (ha : 0 ≤ α) (x : Ω) (j : ℕ) :
    (E.power j).read x = (E.read x)^j := by
  induction j with
  | zero => rw [Paths.power, Paths.unit_read, pow_zero]
  | succ j ih => rw [Paths.power, Paths.mul_read _ _ ha, ih, pow_succ']

include hq hE in
theorem Paths.power_both (j : ℕ) : (E.power j).both (q^j) := by
  induction j with
  | zero => rw [Paths.power, pow_zero]; exact Paths.unit_both
  | succ j ih =>
    rw [Paths.power, pow_succ']
    exact Paths.mul_both hq (pow_nonneg hq _) hE ih

include hq lt in
theorem scalar_remainder (k : ℕ) :
    HasSum (fun j : ℕ => q^(j+k)) (q^k/(1-q)) := by
  simp only [pow_add, div_eq_mul_inv]
  rw [mul_comm (q^k)]
  exact (hasSum_geometric_of_lt_one hq lt).mul_right (q^k)

def Paths.remainder (hq : 0 ≤ q) (lt : q < 1) (hE : E.both q) (k : ℕ) : Paths Ω α n n :=
  Paths.series (fun j => E.power (j+k)) (scalar_remainder hq lt k).summable
    (fun j => E.power_both hq hE (j+k))

theorem Paths.remainder_both (k : ℕ) :
    (E.remainder hq lt hE k).both (q^k/(1-q)) := by
  rw [← (scalar_remainder hq lt k).tsum_eq]
  exact Paths.series_both _ _ _

theorem Paths.remainder_sum (ha : 0 ≤ α) (x : Ω) (k : ℕ) (i j : n) :
    HasSum (fun t : ℕ => ((E.read x)^(t+k)) i j)
      ((E.remainder hq lt hE k).read x i j) := by
  have hs := Paths.series_signed (fun t => E.power (t+k)) (scalar_remainder hq lt k).summable
    (fun t => E.power_both hq hE (t+k)) ha x i j
  rw [Paths.remainder, Paths.series_read _ _ _ ha]
  simp only [Paths.power_read _ ha] at hs ⊢
  exact hs.hasSum

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.Paths.power
#print axioms XuGap.GroupedPaths.Paths.power_read
#print axioms XuGap.GroupedPaths.Paths.power_both
#print axioms XuGap.GroupedPaths.scalar_remainder
#print axioms XuGap.GroupedPaths.Paths.remainder
#print axioms XuGap.GroupedPaths.Paths.remainder_both
#print axioms XuGap.GroupedPaths.Paths.remainder_sum
