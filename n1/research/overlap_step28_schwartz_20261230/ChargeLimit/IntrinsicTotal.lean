import ChargeLimit.IntrinsicSeries
import ChargeLimit.IntrinsicShare

/-! The total weight is strictly positive as soon as one equation
has nonzero left coefficient. All compatible equations contribute
in the same proportion, including those with zero coefficient. -/
noncomputable section
open Paper Filter
open scoped Topology
namespace ChargeLimit.Intrinsic
open Ordered Physical
open Coordinates (Stage nested nested_iff Track)
variable {ι : Type*} {l : Filter ι} {x y u v : ℂ} {f g : ι → ℂ}
variable {a b : ℕ → ℂ}

def mass (a b : ℕ → ℂ) := series (fun j => share (a j) (b j))
def signal (a b : ℕ → ℂ) := series (fun j => shareValue (a j) (b j))

lemma mass_limit (a b : ℕ → ℂ) :
    Tendsto (fun n => subtotal n (fun j => share (a j) (b j))) atTop (𝓝 (mass a b)) :=
  subtotal_limit (m:=id) tendsto_id (r:=fun _ j => share (a j) (b j))
    (fun _ _ => share_bound _ _) (fun _ => tendsto_const_nhds)

lemma mass_pos (ha : ∃ j, a j ≠ 0) (b : ℕ → ℂ) : 0 < mass a b := by
  obtain ⟨j,hj⟩ := ha
  refine lt_of_lt_of_le (mul_pos (budget_pos j) (share_pos hj (b j))) ?_
  apply ge_of_tendsto (mass_limit a b)
  filter_upwards [eventually_gt_atTop j] with n hn
  exact Finset.single_le_sum (f:=fun k => budget k * share (a k) (b k))
    (fun k _ => mul_nonneg (budget_pos k).le (share_nonneg _ _)) (Finset.mem_range.mpr hn)

lemma exact_signal (h : ∀ j, b j = a j * u) : signal a b = (mass a b:ℂ) * u := by
  apply tendsto_nhds_unique
    (subtotal_limit (m:=id) tendsto_id (r:=fun _ j => shareValue (a j) (b j))
      (fun _ _ => value_bound _ _) (fun _ => tendsto_const_nhds))
  refine ((Complex.continuous_ofReal.continuousAt.tendsto.comp
    (mass_limit a b)).mul_const u).congr ?_
  intro n
  simp only [Function.comp_apply,subtotal,Complex.ofReal_sum,Finset.sum_mul,
    smul_eq_mul,Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [proportional (h j),← Complex.coe_smul,smul_eq_mul,mul_assoc]

end ChargeLimit.Intrinsic
