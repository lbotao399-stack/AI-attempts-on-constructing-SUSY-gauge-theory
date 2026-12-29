import XuGap.Sprint19FiniteColumns
import XuGap.Sprint19History

/-!
# A/P comparison on one registered physical record

`a` is the shared real part of the A inverse coupling. The mean price
is multiplied by its square root in physical variables. No P fit, separate
mask marginal, or locally normalized signed measure occurs in this bound.
-/

noncomputable section
namespace XuGap.Sprint19
open Real MeasureTheory

variable {I G R Ω E : Type*} [Fintype I] [DecidableEq I] [DecidableEq G]
  [Fintype R] [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]

def budget (a k K : ℝ) (ε δ S : I → ℝ) : ℝ :=
  k ^ 2 * (∑ i, (K ^ 2 * ε i) ^ 2) / 2 +
    k * ∑ i, (√a * (S i * (K ^ 2 * ε i) + δ i * K)) ^ 2

theorem physical_variance {y a : ℝ} (hy : 0 < y) (c : ℝ) :
    (1 / √y) ^ 2 * (y * c / a) = c / a := by
  rw [div_pow, one_pow, Real.sq_sqrt hy.le, ← mul_div_assoc, ← mul_assoc,
    one_div, inv_mul_cancel₀ hy.ne', one_mul]

theorem physical_shift {y a : ℝ} (hy : 0 < y) (ha : 0 < a) (d : ℝ) :
    √(a / y) * (√y * d) = √a * d := by
  rw [← mul_assoc, ← Real.sqrt_mul (div_nonneg ha.le hy.le), div_mul_cancel₀ _ hy.ne']

theorem guarded_price {a y : ℝ} (hy : 0 < y) (ha : 0 < a) (hu : a ≤ 2 * y)
    {s : ℝ} (hs : 0 ≤ s) : √a * (s / √y) ≤ √2 * s := by
  rw [div_eq_mul_inv, mul_left_comm, ← div_eq_mul_inv, ← Real.sqrt_div ha.le, mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ((div_le_iff₀ hy).mpr hu)) hs

theorem chart_eq_of_params {C D : Matrix I I ℝ} {k u : ℝ}
    (hC : Band C k u) (hD : Band D k u) {m n : I → ℝ} (hc : C = D) (hm : m = n) :
    hC.chart m = hD.chart n := by
  subst D n
  rfl

namespace Windows

variable {w : Windows I G} {A P : Rows G R} {K k u a : ℝ} {ε δ S : I → ℝ}
  {H : History I Ω} {F B : Ω → E}

theorem Agree.chart_eq (h : w.Agree A P) (hA : Band (w.cov A) k u)
    (hP : Band (w.cov P) k u) :
    hA.chart (w.mean A) = hP.chart (w.mean P) :=
  chart_eq_of_params hA hP h.params.1 h.params.2

theorem Agree.read_eq (h : w.Agree A P) (hA : Band (w.cov A) k u)
    (hP : Band (w.cov P) k u) (a : ℝ) (he : ∀ᵐ z ∂H.base, F z = B z) :
    H.read (hA.chart (w.mean A)) a F = H.read (hP.chart (w.mean P)) a B := by
  rw [h.chart_eq hA hP]
  apply integral_congr_ae
  filter_upwards [he] with z hz
  rw [hz]

namespace Control

variable [Fintype G] (h : w.Control A P K ε δ S)
include h

theorem entropy_price (ha : 0 < a) (hA : Band (w.cov A) k u)
    (hP : Band (w.cov P) k u) :
    (hA.chart (w.mean A)).divergence (hP.chart (w.mean P)) a ≤ budget a k K ε δ S := by
  refine (Chart.divergence_le (A := hA.chart (w.mean A))
    (P := hP.chart (w.mean P)) hA hP ha).trans ?_
  unfold budget
  refine add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.covariance_price (sq_nonneg k)) (by norm_num)) ?_
  change a * k * (∑ i, (w.mean A i - w.mean P i) ^ 2) ≤ _
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_pow, Real.sq_sqrt ha.le, ← mul_assoc, mul_comm k a]
  have e := pow_le_pow_left₀ (abs_nonneg _) (h.mean_price i) 2
  rw [sq_abs] at e
  exact mul_le_mul_of_nonneg_left e (mul_nonneg ha.le hA.kpos.le)

theorem joint_l1 (ha : 0 < a) (hA : Band (w.cov A) k u)
    (hP : Band (w.cov P) k u) (H : History I Ω) :
    (∫ z, |H.density (hA.chart (w.mean A)) a z -
      H.density (hP.chart (w.mean P)) a z| ∂H.base) ≤ √(budget a k K ε δ S) :=
  H.l1_price _ _ ha (h.entropy_price ha hA hP)

/-- The whole-map change stays inside the overlap integral. The first term
is paid solely by local column data and the two native second moments. -/
theorem joint_read (ha : 0 < a) (hA : Band (w.cov A) k u)
    (hP : Band (w.cov P) k u)
    (hf : H.FiniteRead (hA.chart (w.mean A)) a F)
    (hb : H.FiniteRead (hP.chart (w.mean P)) a B) :
    ‖H.read (hA.chart (w.mean A)) a F - H.read (hP.chart (w.mean P)) a B‖ ≤
      √(budget a k K ε δ S / 2 *
        (H.second (hA.chart (w.mean A)) a F + H.second (hP.chart (w.mean P)) a B)) +
      H.change (hA.chart (w.mean A)) (hP.chart (w.mean P)) a F B :=
  History.compare ha hf hb (h.entropy_price ha hA hP)

end Control
end Windows
end XuGap.Sprint19

#print axioms XuGap.Sprint19.physical_variance
#print axioms XuGap.Sprint19.physical_shift
#print axioms XuGap.Sprint19.guarded_price
#print axioms XuGap.Sprint19.chart_eq_of_params
#print axioms XuGap.Sprint19.Windows.Agree.chart_eq
#print axioms XuGap.Sprint19.Windows.Agree.read_eq
#print axioms XuGap.Sprint19.Windows.Control.entropy_price
#print axioms XuGap.Sprint19.Windows.Control.joint_l1
#print axioms XuGap.Sprint19.Windows.Control.joint_read
