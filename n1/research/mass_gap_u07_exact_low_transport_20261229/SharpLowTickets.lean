import XuGap.SharpLowCenters
import XuGap.SharpLowTraffic

/-!
# The coefficients in the path count are the actual advance weights

One ticket consists of an output root, a child and the entire choice
of an input site and path. Its weight is zero at an irregular root.
-/

noncomputable section
open XuGap.Sprint07.Actual XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.SharpLow

abbrev Ticket (n m : ℕ) (I A : Type*) := Site m × I × Site n × A

variable {n m : ℕ} {A I : Type*} [Fintype A] [Fintype I]
    (p : Site m → Site n × A → ℝ)
    (T : Site m → Site n × A → Fibre →ₗᵢ[ℂ] Fibre)
    (b : ℝ) (bad : Site m → Bool) (v : Fine n) (z : Site m → I → Fibre)

def price (i : Ticket n m I A) : ℝ := if bad i.1 then 0 else p i.1 i.2.2

def placed (i : Ticket n m I A) := values T v i.1 i.2.2

def center (i : Ticket n m I A) := z i.1 i.2.1

omit [Fintype A] [Fintype I] in
theorem price_pos (hp : ∀ r a, 0 ≤ p r a) (i : Ticket n m I A) : 0 ≤ price p bad i := by
  unfold price
  split
  · exact le_rfl
  · exact hp _ _

theorem sum_tickets :
    (∑ r, trial p T bad v z r) =
      ∑ i : Ticket n m I A, price p bad i * ‖placed T v i - center z i‖^2 := by
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  rw [Fintype.sum_prod_type]
  cases h : bad r <;> simp [trial,price,placed,center,h]

theorem total_tickets (hp : ∀ r a, 0 ≤ p r a)
    (hc : ∀ t, b^4 * (∑ r, ∑ o, p r (t,o)) = 1)
    (hcard : (Fintype.card I : ℝ) = b^4) :
    (∑ i : Ticket n m I A, price p bad i * ‖placed T v i‖^2) ≤ ‖v‖^2 := by
  rw [← path_square p T b hc v,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  rw [Fintype.sum_prod_type]
  by_cases h : bad r = true
  · simp only [price,h,if_true,zero_mul,Finset.sum_const_zero]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun a _ => mul_nonneg (hp r a) (sq_nonneg _))
  · simp only [price,h,if_false,placed,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcard]
    exact le_rfl

theorem mismatch (hp : ∀ r a, 0 ≤ p r a)
    (hc : ∀ t, b^4 * (∑ r, ∑ o, p r (t,o)) = 1)
    (hcard : (Fintype.card I : ℝ) = b^4) (δ : ℝ) :
    (∑ i : Ticket n m I A, price p bad i * (δ^2 * ‖placed T v i‖^2)) ≤ δ^2 * ‖v‖^2 := by
  have h := mul_le_mul_of_nonneg_left (total_tickets p T b bad v hp hc hcard) (sq_nonneg δ)
  rw [Finset.mul_sum] at h
  simpa only [mul_left_comm (δ^2)] using h

#print axioms XuGap.SharpLow.Ticket
#print axioms XuGap.SharpLow.price
#print axioms XuGap.SharpLow.placed
#print axioms XuGap.SharpLow.center
#print axioms XuGap.SharpLow.price_pos
#print axioms XuGap.SharpLow.sum_tickets
#print axioms XuGap.SharpLow.total_tickets
#print axioms XuGap.SharpLow.mismatch

end XuGap.SharpLow
