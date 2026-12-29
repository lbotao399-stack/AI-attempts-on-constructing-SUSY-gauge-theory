import ResidualLaw.SeaChanged

/-! Exact telescoping over occurrences, followed by a separate height
summation at each occurrence. The comparison does not require a
positive lower bound on a nonzero singular value. -/
noncomputable section
open Finset MeasureTheory
open scoped Matrix BigOperators
namespace XuGap
open OriginalMeasure OriginalMeasure.Occupied ActualFiniteSU2OverlapU01
set_option maxHeartbeats 3700000
set_option maxRecDepth 6300
variable {ι : Type} [LinearOrder ι]

def sea_replace (f g : ι → ℂ) (i j : ι) :=
  if j = i then f j - g j else if j < i then f j else g j

theorem sea_telescope (s : Finset ι) (f g : ι → ℂ) :
    (∏ i ∈ s, f i) - (∏ i ∈ s, g i) =
      ∑ i ∈ s, ∏ j ∈ s, sea_replace f g i j := by
  induction s using Finset.induction_on_max with
  | h0 => simp
  | step k s hk ih =>
    have hn : k ∉ s := fun h => (hk k h).false
    have a : (∏ j ∈ s, sea_replace f g k j) = ∏ j ∈ s, f j := by
      refine prod_congr rfl fun j hj => ?_
      rw [sea_replace,if_neg (hk j hj).ne,if_pos (hk j hj)]
    have b : (∑ i ∈ s, ∏ j ∈ insert k s, sea_replace f g i j) =
        g k * (∑ i ∈ s, ∏ j ∈ s, sea_replace f g i j) := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [prod_insert hn,show sea_replace f g i k = g k by
        rw [sea_replace,if_neg (hk i hi).ne',if_neg (not_lt.mpr (hk i hi).le)]]
    rw [sum_insert hn,b,← ih,prod_insert hn,prod_insert hn,prod_insert hn,a,
      show sea_replace f g k k = f k - g k by simp [sea_replace]]
    ring

variable [Fintype ι]
theorem sea_tensor_sum (S : Finset ℝ) (f : ι → ℝ → ℂ) :
    (∑ σ ∈ Fintype.piFinset (fun _ : ι => S), ‖∏ j, f j (σ j)‖) =
      ∏ j, ∑ s ∈ S, ‖f j s‖ := by
  classical
  simp only [norm_prod]
  exact Finset.sum_prod_piFinset S (fun j s => ‖f j s‖)

theorem sea_tensor_variation (S : Finset ℝ) (f g : ι → ℝ → ℂ)
    (B : ι → ℝ) (bf : ∀ i, ∑ s ∈ S, ‖f i s‖ ≤ B i)
    (bg : ∀ i, ∑ s ∈ S, ‖g i s‖ ≤ B i) :
    (∑ σ ∈ Fintype.piFinset (fun _ : ι => S),
        ‖(∏ j, f j (σ j)) - (∏ j, g j (σ j))‖) ≤
      ∑ i, (∏ j ∈ univ.erase i, B j) * ∑ s ∈ S, ‖f i s - g i s‖ := by
  let a := fun (i j : ι) (s : ℝ) => sea_replace (fun k => f k s) (fun k => g k s) i j
  calc
    _ ≤ ∑ σ ∈ Fintype.piFinset (fun _ : ι => S),
        ∑ i, ‖∏ j, a i j (σ j)‖ := by
      refine sum_le_sum fun σ _ => ?_
      rw [sea_telescope]
      exact norm_sum_le _ _
    _ = ∑ i, ∏ j, ∑ s ∈ S, ‖a i j s‖ := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sea_tensor_sum S (a i)
    _ ≤ _ := by
      refine sum_le_sum fun i _ => ?_
      rw [← Finset.prod_erase_mul _ _ (mem_univ i)]
      have e : (∑ s ∈ S, ‖a i i s‖) = ∑ s ∈ S, ‖f i s - g i s‖ := by
        simp only [a,sea_replace,if_true]
      rw [e]
      refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod
        (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) ?_)
        (sum_nonneg fun _ _ => norm_nonneg _)
      intro j hj
      have ne := (mem_erase.mp hj).1
      by_cases p : j < i
      · simpa only [a,sea_replace,if_neg ne,if_pos p] using bf j
      · simpa only [a,sea_replace,if_neg ne,if_neg p] using bg j

#print axioms XuGap.sea_replace
#print axioms XuGap.sea_telescope
#print axioms XuGap.sea_tensor_sum
#print axioms XuGap.sea_tensor_variation
end XuGap
