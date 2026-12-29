import Pairing

noncomputable section
namespace Overlap.GaugeIncidence
set_option maxHeartbeats 1000000

open Finset

variable {ι : Type*} [DecidableEq ι]

def maskValue (m g x : ℝ) := m + g * (x - m)

theorem mask_identity (m x : ℝ) : maskValue m 1 x = x := by
  unfold maskValue
  ring

theorem mask_contact (m g x : ℝ) : maskValue m g x - x = -(1 - g) * (x - m) := by
  unfold maskValue
  ring

theorem mask_composition (m g h x : ℝ) : maskValue m h (maskValue m g x) =
    maskValue m (h * g) x := by
  unfold maskValue
  ring

/-- The current identity survives when the very same incidence
    is applied to the measured factors in every row. -/
theorem mask_linearity (m n x y g c : ℝ) :
    maskValue (m + c * n) g (x + c * y) =
     maskValue m g x + c * maskValue n g y := by
  unfold maskValue
  ring

omit [DecidableEq ι] in
theorem weighted_mean (S : Finset ι) (w m g x : ι → ℝ) :
    (∑ i ∈ S, w i * maskValue (m i) (g i) (x i)) - (∑ i ∈ S, w i * m i) =
    ∑ i ∈ S, w i * g i * (x i - m i) := by
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold maskValue
  ring

theorem incidence_expand (S : Finset ι) (b : ι → ℝ) :
    (∏ i ∈ S, (1 - b i)) = ∑ T ∈ S.powerset, ∏ i ∈ T, - b i := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_powerset_insert ha, ih, sub_mul, one_mul, sub_eq_add_neg]
    congr 1
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl ?_
    intro t ht
    have hat : a ∉ t := fun h => ha ((mem_powerset.mp ht) h)
    rw [prod_insert hat, neg_mul]

theorem mask_restriction (A B : Finset ι) (h : Disjoint A B)
    (m x : ℝ) (g : ι → ℝ) :
    maskValue m (∏ i ∈ A ∪ B, g i) x =
      maskValue m (∏ i ∈ A, g i) (maskValue m (∏ i ∈ B, g i) x) := by
  rw [prod_union h, mask_composition]

theorem incidence_inverse (S : Finset ι) (h : S.Nonempty) :
    ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card = 0 := by
  simpa [zero_pow (card_pos.mpr h).ne'] using (incidence_expand S (fun _ => 1)).symm

#print axioms Overlap.GaugeIncidence.maskValue
#print axioms Overlap.GaugeIncidence.mask_identity
#print axioms Overlap.GaugeIncidence.mask_contact
#print axioms Overlap.GaugeIncidence.mask_composition
#print axioms Overlap.GaugeIncidence.mask_linearity
#print axioms Overlap.GaugeIncidence.weighted_mean
#print axioms Overlap.GaugeIncidence.incidence_expand
#print axioms Overlap.GaugeIncidence.mask_restriction
#print axioms Overlap.GaugeIncidence.incidence_inverse

end Overlap.GaugeIncidence
