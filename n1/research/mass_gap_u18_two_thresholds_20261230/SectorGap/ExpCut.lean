import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A relative enclosure using finitely many powers

On a bounded interval the exponential weight has a uniform one-sided
polynomial approximation. The degree grows linearly with the action
bound for fixed relative accuracy. No derivatives of the partition
function or exponential tail estimates are inputs.
-/

noncomputable section
namespace SectorGap.ExpCut

def term (x : ℝ) (j : ℕ) := x^j / (j.factorial : ℝ)
def part (m : ℕ) (x : ℝ) := ∑ j ∈ Finset.range m, term x j

theorem mass (x : ℝ) : HasSum (term x) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp ℝ x

theorem first (x : ℝ) : HasSum (fun j : ℕ => (j:ℝ) * term x j) (x * Real.exp x) := by
  rw [← hasSum_nat_add_iff' 1,Finset.sum_range_one,Nat.cast_zero,zero_mul,sub_zero]
  refine (mass x).mul_left x |>.congr_fun ?_
  intro j
  have h : (j:ℝ)+1 ≠ 0 := by positivity
  simp only [term,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp
  ring

theorem below (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : part m x ≤ Real.exp x :=
  sum_le_hasSum _ (fun j _ => by unfold term; positivity) (mass x)

theorem residual (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (m:ℝ) * (Real.exp x - part m x) ≤ x * Real.exp x := by
  let f (j : ℕ) := if j < m then term x j else 0
  have cut : HasSum f (part m x) := by
    have eq : part m x = ∑ j ∈ Finset.range m, f j := by
      exact Finset.sum_congr rfl fun j hj => (if_pos (Finset.mem_range.mp hj)).symm
    rw [eq]
    exact hasSum_sum_of_ne_finset_zero fun j hj => if_neg (mt Finset.mem_range.mpr hj)
  refine hasSum_le (fun j => ?_) (((mass x).sub cut).mul_left (m:ℝ)) (first x)
  have t : 0 ≤ term x j := by unfold term; positivity
  by_cases h : j < m
  · simpa only [f,if_pos h,sub_self,mul_zero] using mul_nonneg (Nat.cast_nonneg (α := ℝ) j) t
  · rw [show f j = 0 from if_neg h,sub_zero]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_not_gt h) t

theorem enclose {m : ℕ} {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (hm : 0 < m)
    (h : (1+r)*x ≤ r*m) : Real.exp x ≤ (1+r) * part m x := by
  have b : (0:ℝ) < m := by exact_mod_cast hm
  apply le_of_mul_le_mul_left _ b
  have i := mul_le_mul_of_nonneg_left (residual m hx) (show 0 ≤ 1+r by linarith)
  have j := mul_le_mul_of_nonneg_right h (Real.exp_pos x).le
  linarith only [i,j]

def shift (M t : ℝ) := |t| * M
def order (M t r : ℝ) : ℕ := ⌈(1+r) * (2 * shift M t) / r⌉₊ + 1
def price (M t r s : ℝ) :=
  Real.exp (-shift M t) * part (order M t r) (shift M t + t*s)

theorem bounds {M s r : ℝ} (hs : |s| ≤ M) (t : ℝ) (hr : 0 < r) :
    price M t r s ≤ Real.exp (t*s) ∧ Real.exp (t*s) ≤ (1+r) * price M t r s := by
  have b : |t*s| ≤ shift M t := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)
  let x := shift M t + t*s
  have hx : 0 ≤ x := by unfold x; linarith [(abs_le.mp b).1]
  have hx' : x ≤ 2 * shift M t := by unfold x; linarith [(abs_le.mp b).2]
  have deg : (1+r) * x ≤ r * (order M t r : ℝ) := by
    apply (mul_le_mul_of_nonneg_left hx' (show 0 ≤ 1+r by linarith)).trans
    rw [mul_comm r,← div_le_iff₀ hr,order,Nat.cast_add,Nat.cast_one]
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  have eq : Real.exp (t*s) = Real.exp (-shift M t) * Real.exp x := by
    rw [← Real.exp_add]
    simp [x]
  rw [eq,price]
  refine ⟨mul_le_mul_of_nonneg_left (below _ hx) (Real.exp_pos _).le,?_⟩
  rw [mul_left_comm (1+r)]
  exact mul_le_mul_of_nonneg_left (enclose hx hr (Nat.succ_pos _) deg) (Real.exp_pos _).le

theorem positive {M s r : ℝ} (hs : |s| ≤ M) (t : ℝ) (hr : 0 < r) :
    0 < price M t r s :=
  pos_of_mul_pos_right ((Real.exp_pos (t*s)).trans_le (bounds hs t hr).2) (by linarith)

end SectorGap.ExpCut

#print axioms SectorGap.ExpCut.mass
#print axioms SectorGap.ExpCut.first
#print axioms SectorGap.ExpCut.below
#print axioms SectorGap.ExpCut.residual
#print axioms SectorGap.ExpCut.enclose
#print axioms SectorGap.ExpCut.bounds
#print axioms SectorGap.ExpCut.positive
