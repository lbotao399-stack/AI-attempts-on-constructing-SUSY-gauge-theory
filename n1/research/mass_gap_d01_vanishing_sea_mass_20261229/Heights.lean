import Pairing

noncomputable section
namespace Overlap.SeaMass
set_option maxHeartbeats 1000000


/-! Every endpoint has an independent height assignment. The bound uses
only one integrated difference of a pair and deterministic budgets on
the other factors. -/

variable {ι α : Type*} [DecidableEq ι] [Fintype ι]

def price (s : Finset α) (x y : ι → α → ℂ) (i : ι) : ℝ :=
  ∑ c ∈ s, ‖x i c - y i c‖

def summed (s : Finset α) (x y : ι → α → ℂ) : ℝ :=
  ∑ f ∈ Fintype.piFinset (fun _ : ι ↦ s),
    ‖(∏ i, x i (f i)) - (∏ i, y i (f i))‖

lemma one_position (s : Finset α) (x y : ι → α → ℂ) (i : ι) {B : ℝ}
    (_hb : 0 ≤ B) (h : ∀ j, (∑ c ∈ s, (‖x j c‖ + ‖y j c‖)) ≤ B) :
    (∑ f ∈ Fintype.piFinset (fun _ : ι ↦ s),
       ∏ j, ticket (fun k ↦ x k (f k)) (fun k ↦ y k (f k)) i j)
      ≤ price s x y i * B ^ (Fintype.card ι - 1) := by
  let g : ι → α → ℝ :=
    fun j c ↦ if j = i then ‖x j c - y j c‖ else ‖x j c‖ + ‖y j c‖
  change (∑ f ∈ Fintype.piFinset (fun _ : ι ↦ s), ∏ j, g j (f j)) ≤ _
  rw [Finset.sum_prod_piFinset s g, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have he : ∑ c ∈ s, g i c = price s x y i := by simp [g, price]
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  calc
    _ ≤ ∏ _j ∈ Finset.univ.erase i, B := by
      refine Finset.prod_le_prod (fun j _ ↦ Finset.sum_nonneg fun c _ ↦ ?_) ?_
      · unfold g
        split <;> positivity
      · intro j hj
        simpa only [g, if_neg (Finset.mem_erase.mp hj).1] using h j
    _ = B ^ (Fintype.card ι - 1) := by simp

theorem all_assignments (s : Finset α) (x y : ι → α → ℂ) {B : ℝ}
    (hb : 0 ≤ B) (h : ∀ j, (∑ c ∈ s, (‖x j c‖ + ‖y j c‖)) ≤ B) :
    summed s x y ≤ (∑ i, price s x y i) * B ^ (Fintype.card ι - 1) := by
  unfold summed
  refine le_trans (Finset.sum_le_sum fun f _ ↦
    product_error Finset.univ (fun i ↦ x i (f i)) (fun i ↦ y i (f i))) ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ one_position s x y i hb h

theorem average_all {β : Type*} (s : β → Finset α) (x y : β → ι → α → ℂ)
    (d : Finset β) (w : β → ℝ) {B E : ℝ}
    (hw : ∀ b ∈ d, 0 ≤ w b) (hb : 0 ≤ B)
    (hB : ∀ b ∈ d, ∀ j, (∑ c ∈ s b, (‖x b j c‖ + ‖y b j c‖)) ≤ B)
    (hE : ∀ i, (∑ b ∈ d, w b * price (s b) (x b) (y b) i) ≤ E) :
    (∑ b ∈ d, w b * summed (s b) (x b) (y b))
      ≤ (Fintype.card ι : ℝ) * E * B ^ (Fintype.card ι - 1) := by
  calc
    _ ≤ ∑ b ∈ d, (∑ i, w b * price (s b) (x b) (y b) i)
             * B ^ (Fintype.card ι - 1) := by
      refine Finset.sum_le_sum fun b h ↦ ?_
      rw [← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (all_assignments _ _ _ hb (hB b h)) (hw b h)
    _ ≤ _ := by
      rw [← Finset.sum_mul, Finset.sum_comm]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hb _)
      convert Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hE i) using 1
      simp

#print axioms Overlap.SeaMass.price
#print axioms Overlap.SeaMass.summed
#print axioms Overlap.SeaMass.one_position
#print axioms Overlap.SeaMass.all_assignments
#print axioms Overlap.SeaMass.average_all

end Overlap.SeaMass
