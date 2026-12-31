import ChargeLimit.Track
import ChargeLimit.IntrinsicDecode
import Mathlib.Analysis.Normed.Group.Tannery

/-! Triangular finite sums, with a data-independent summable
majorant. No convergence rate at a fixed index is used. -/
noncomputable section
open Paper Filter
open scoped Topology
namespace ChargeLimit.Intrinsic
open Ordered Physical
open Coordinates (Stage nested nested_iff Track)
variable {ι : Type*} {l : Filter ι} {x y u v : ℂ} {f g : ι → ℂ}

def budget (j : ℕ) : ℝ := (1 / 2 : ℝ)^j

lemma budget_pos (j : ℕ) : 0 < budget j := by unfold budget; positivity

lemma budget_sum : Summable budget :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

def subtotal (n : ℕ) (a : ℕ → V) := ∑ j ∈ Finset.range n, budget j • a j
def series (a : ℕ → V) := ∑' j, budget j • a j

omit [CompleteSpace V] in
lemma subtotal_eq (n : ℕ) (a : ℕ → V) :
    subtotal n a = ∑' j, if j < n then budget j • a j else 0 := by
  rw [tsum_eq_sum (s:=Finset.range n) (fun j h => if_neg (by simpa using h))]
  exact Finset.sum_congr rfl fun j h => (if_pos (Finset.mem_range.mp h)).symm

theorem subtotal_limit {m : ι → ℕ} (hm : Tendsto m l atTop) {r : ι → ℕ → V} {a : ℕ → V}
    (hr : ∀ i j, ‖r i j‖ ≤ 1) (ht : ∀ j, Tendsto (fun i => r i j) l (𝓝 (a j))) :
    Tendsto (fun i => subtotal (m i) (r i)) l (𝓝 (series a)) := by
  simp only [subtotal_eq,series]
  apply tendsto_tsum_of_dominated_convergence budget_sum
  · intro j
    refine ((ht j).const_smul (budget j)).congr' ?_
    filter_upwards [hm.eventually (eventually_gt_atTop j)] with i hi
    exact (if_pos hi).symm
  refine Eventually.of_forall fun i j => ?_
  split
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (budget_pos j)]
    exact mul_le_of_le_one_right (budget_pos j).le (hr i j)
  rw [norm_zero]
  exact (budget_pos j).le

end ChargeLimit.Intrinsic
