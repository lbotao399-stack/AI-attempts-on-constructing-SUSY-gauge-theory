import SoftRank.Native

/-! One lower factor per native complex coordinate, with no division by the vacuum. -/
noncomputable section
namespace SoftRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset
open scoped ComplexOrder
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
open XuGap.ActualU1PolaritySpectralU01
variable {n : ℕ} [NeZero n] {β m t b : ℝ} {p r : ℕ}
  {U : Config n} {keep : ℝ → Bool}
variable {R : ℝ} {k : ℕ}

def lift (m t : ℝ) (p : ℕ) (d : ℝ) := raised m d ^ p + t^(2*p)

theorem lift_nonneg (ha : 0 ≤ m) (hb : m ≤ 1) {d : ℝ} (hd : 0 ≤ d) (t : ℝ) (p : ℕ) :
    0 ≤ lift m t p d := by
  rw [lift,pow_mul]
  exact add_nonneg (pow_nonneg (raised_nonneg ha hb hd) _) (pow_nonneg (sq_nonneg _) _)

theorem base_lift (hp : 0 < p) (m d : ℝ) : lift m 0 p d = raised m d ^ p := by
  rw [lift,zero_pow (by positivity : 2*p ≠ 0),add_zero]

theorem lift_le (hp : 0 < p) (m d t : ℝ) : lift m 0 p d ≤ lift m t p d := by
  rw [base_lift hp,lift,pow_mul]
  exact le_add_of_nonneg_right (pow_nonneg (sq_nonneg _) _)

theorem single (ha : 0 ≤ m) (hb : m ≤ 1) (hp : 0 < p)
    (ht : R^2 * (m^2+b^2) ≤ t^2) {d : ℝ} (hd : 0 ≤ d) (hl : d ≤ b^2) :
    R^(2*p) * lift m 0 p d ≤ lift m t p d := by
  rw [base_lift hp,lift,pow_mul,← mul_pow,pow_mul]
  have he := (mul_le_mul_of_nonneg_left (raised_bound (m:=m) hd hl) (sq_nonneg R)).trans ht
  have hn := raised_nonneg ha hb hd
  exact (pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) hn) he _).trans
    (le_add_of_nonneg_left (pow_nonneg hn _))

theorem mask_prod (ha : 0 ≤ m) (hb : m ≤ 1) (hp : 0 < p) (hr : 1 ≤ R)
    (ht : R^2 * (m^2+b^2) ≤ t^2) (hk : 2*k ≤ (energyMask U keep).rank)
    (hc : ∀ d, keep d → d ≤ b^2) :
    (R^k)^(4*p) * ∏ i, lift m 0 p (energyEigen U i) ≤
      ∏ i, lift m t p (energyEigen U i) := by
  let S := chosen U keep
  have hn : ∀ i, 0 ≤ lift m 0 p (energyEigen U i) :=
    fun i => lift_nonneg ha hb (energy_eigen_nonnegative _ _) _ _
  have e : (R^k)^(4*p) ≤ ∏ i : Slot n, if i ∈ S then R^(2*p) else 1 := by
    rw [← prod_filter,show univ.filter (fun i => i ∈ S) = S by ext; simp,
      prod_const,← pow_mul,← pow_mul]
    apply pow_le_pow_right₀ hr
    calc
      _ = (2*p)*(2*k) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (hk.trans (energy_rank U keep))
  refine (mul_le_mul_of_nonneg_right e (prod_nonneg fun i _ => hn i)).trans ?_
  rw [← prod_mul_distrib]
  have hr' : 0 < R := zero_lt_one.trans_le hr
  refine prod_le_prod ?_ fun i _ => ?_
  · intro i _
    exact mul_nonneg (by split <;> positivity) (hn i)
  · split
    next h =>
      exact single ha hb hp ht (energy_eigen_nonnegative U i) (hc _ (mem_filter.mp h).2)
    rw [one_mul]
    exact lift_le hp _ _ _

#print axioms SoftRank.lift
#print axioms SoftRank.lift_nonneg
#print axioms SoftRank.base_lift
#print axioms SoftRank.lift_le
#print axioms SoftRank.single
#print axioms SoftRank.mask_prod

end SoftRank
end
