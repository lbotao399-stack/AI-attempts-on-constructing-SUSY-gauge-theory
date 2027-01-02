import ModeProduct.Spectral

/-! Use the fourth root of each Gram eigenvalue, bounded below by the row scale. The fourth power is the one dictated by the Majorana congruence. -/
namespace XuGap.ModeProduct
noncomputable section
open scoped BigOperators

section
variable (r : ℝ) (hr : 0 < r)

def weight (x : ℝ) := Real.sqrt (Real.sqrt x)
def capped (x : ℝ) := max r (weight x)
def factor (x : ℝ) := (capped r x)⁻¹

theorem root {x : ℝ} (hx : 0 ≤ x) : (weight x)^4 = x := by
  rw [weight,show 4 = 2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt hx]

theorem monotone : Monotone weight :=
  fun _ _ h => Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h)

theorem unit {x : ℝ} (hx : x ≤ 1) : weight x ≤ 1 := by
  simpa [weight] using monotone hx

include hr

theorem positive (x : ℝ) : 0 < capped r x := hr.trans_le (le_max_left _ _)

theorem bound (x : ℝ) : |factor r x| ≤ r⁻¹ := by
  rw [factor,abs_of_pos (inv_pos.mpr (positive r hr x))]
  exact inv_anti₀ hr (le_max_left _ _)

theorem kinetic {x : ℝ} (hx : 0 ≤ x) : |x * (factor r x)^4| ≤ 1 := by
  have d := positive r hr x
  rw [abs_of_nonneg (by positivity),factor,inv_pow,← div_eq_mul_inv,
    div_le_one (pow_pos d _)]
  exact (root hx).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) _)

theorem derivative {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1) : |x * (factor r x)^2| ≤ 1 := by
  have d := positive r hr x
  rw [abs_of_nonneg (by positivity),factor,inv_pow,← div_eq_mul_inv,
    div_le_one (pow_pos d _)]
  have b := pow_le_one₀ (show 0 ≤ weight x from Real.sqrt_nonneg _) (unit h) (n:=2)
  have a : x ≤ (weight x)^2 := by
    calc
      _ = (weight x)^2 * (weight x)^2 := by rw [← pow_add,root hx]
      _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) b
  exact a.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) _)

theorem continuous : Continuous (factor r) := by
  have d : Continuous (capped r) := by unfold capped weight; fun_prop
  exact d.inv₀ (fun x => (positive r hr x).ne')

end

/-! Compute the two transformed Gram matrices and their costs without inverting any zero mode. -/
section
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
open PowerTrace (along det_along norm_along)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (A : Matrix ι ι ℂ)
local notation "L" => star A * A
variable (r : ℝ) (hr : 0 < r)

def changeBasis := cfc (factor r) L
def product := ∏ i, capped r (spectrum A i)
local notation "T" => changeBasis A r
local notation "d" => spectrum A
local notation "V" => frame A

theorem diagonal : T = along V (fun i => factor r (d i)) := evaluate A _

theorem self : star T = T := by
  rw [diagonal]
  unfold along
  rw [← map_star]
  congr 1
  ext i k
  by_cases e : i=k
  · subst k; simp
  · simp [e,Ne.symm e]

theorem gram (k : ℕ) :
    star (A * T^k) * (A * T^k) = along V (fun i => d i * (factor r (d i))^(k+k)) := by
  rw [star_mul,star_pow,self,← mul_assoc,mul_assoc _ (star A),diagonalize,
    diagonal,PowerTrace.pow,PowerTrace.mul,PowerTrace.mul]
  congr 1
  funext i
  rw [pow_add,mul_comm _ (d i),mul_assoc]

theorem determinant : (T).det = ((product A r:ℝ):ℂ)⁻¹ := by
  rw [diagonal,det_along,product,← Complex.ofReal_inv,← Finset.prod_inv_distrib]
  rfl

include hr in
theorem positive_product : 0 < product A r :=
  Finset.prod_pos (fun _ _ => positive r hr _)

variable [Nonempty ι]
include hr

theorem cost : ‖T‖ ≤ r⁻¹ := by
  rw [diagonal]
  exact norm_along _ _ (by positivity) (fun _ => bound r hr _)

theorem kinetic_norm : ‖A * T^2‖ ≤ 1 := by
  have a : ‖star (A*T^2)*(A*T^2)‖ ≤ 1 := by
    rw [gram]
    exact norm_along _ _ zero_le_one (fun i => kinetic r hr (nonnegative A i))
  rw [CStarRing.norm_star_mul_self] at a
  nlinarith

theorem derivative_norm (a : ‖A‖ ≤ 1) : ‖A*T‖ ≤ 1 := by
  have b : ‖star (A*T^1)*(A*T^1)‖ ≤ 1 := by
    rw [gram]
    exact norm_along _ _ zero_le_one
      (fun i => derivative r hr (nonnegative A i) (interval A a i))
  rw [pow_one,CStarRing.norm_star_mul_self] at b
  nlinarith

end

end
end XuGap.ModeProduct
#print axioms XuGap.ModeProduct.weight
#print axioms XuGap.ModeProduct.capped
#print axioms XuGap.ModeProduct.factor
#print axioms XuGap.ModeProduct.root
#print axioms XuGap.ModeProduct.monotone
#print axioms XuGap.ModeProduct.unit
#print axioms XuGap.ModeProduct.positive
#print axioms XuGap.ModeProduct.bound
#print axioms XuGap.ModeProduct.kinetic
#print axioms XuGap.ModeProduct.derivative
#print axioms XuGap.ModeProduct.continuous
#print axioms XuGap.ModeProduct.changeBasis
#print axioms XuGap.ModeProduct.product
#print axioms XuGap.ModeProduct.diagonal
#print axioms XuGap.ModeProduct.self
#print axioms XuGap.ModeProduct.gram
#print axioms XuGap.ModeProduct.determinant
#print axioms XuGap.ModeProduct.positive_product
#print axioms XuGap.ModeProduct.cost
#print axioms XuGap.ModeProduct.kinetic_norm
#print axioms XuGap.ModeProduct.derivative_norm
