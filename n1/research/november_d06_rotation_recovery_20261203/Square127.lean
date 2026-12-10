import Mathlib.Tactic.Abel
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators
namespace D06Square127
/-- Absolute endpoint-vector comparison after deleting a real or tilted stored bond. -/
theorem thin (s t h a b : ℚ) (hst : s≤t)
    (hab : 0≤a*b) (hh : h≤s*a*b) : h≤t*a*b := by
  nlinarith only [hh, mul_nonneg (sub_nonneg.mpr hst) hab]
/-- Finite symmetric compression. No commutation is assumed between the
  site-dependent degree penalty and the pooled scalar Green matrix. -/
theorem pooled {ι : Type*} (S : Finset ι) (G : ι → ι → ℚ) (a : ι → ℚ)
    (r : ι → ℚ) (hn : ∀ i ∈ S, ∀ j ∈ S, 0≤G i j) (hs : ∀ i j, G i j=G j i)
    (hr : ∀ i ∈ S, ∑ j ∈ S, G i j ≤ r i) :
    ∑ i ∈ S, ∑ j ∈ S, G i j*a i*a j ≤ ∑ i ∈ S, r i*(a i)^2 := by
  have h : ∑ i ∈ S, ∑ j ∈ S, G i j*a i*a j ≤
      ∑ i ∈ S, ∑ j ∈ S, (G i j * (a i)^2/2 + G i j * (a j)^2/2) := by
    apply Finset.sum_le_sum; intro i hi; apply Finset.sum_le_sum; intro j hj
    nlinarith only [mul_nonneg (hn i hi j hj) (sq_nonneg (a i-a j))]
  have swap : ∑ i ∈ S, ∑ j ∈ S, G i j*(a j)^2/2 =
      ∑ i ∈ S, ∑ j ∈ S, G i j*(a i)^2/2 := by
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _; rw [hs j i]
  simp only [Finset.sum_add_distrib] at h
  rw [swap] at h
  calc
    _ ≤ _ := h
    _ = ∑ i ∈ S, (∑ j ∈ S, G i j)*(a i)^2 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_add_distrib, Finset.sum_mul]; apply Finset.sum_congr rfl
      intro j _; ring
    _ ≤ _ := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hr i hi) (sq_nonneg _)

/-- Killed 1d marginal recurrence, with two noncommuted transverse directions summed. -/
theorem plane_arc (a k q : ℚ) (eq : a*q=k*(1+q^2)) (n : ℕ) :
    a*q^(n+1)= k*(q^n+q^(n+2)) := by
  calc _ = (a*q)*q^n := by ring
       _ = (k*(1+q^2))*q^n := by rw [eq]
       _ = _ := by ring
theorem plane_origin (a k q g : ℚ) (eq : (a-2*k*q)*g=1) :
    a*g-k*(q*g+q*g)=1 := by linarith only [eq]
/-- Bound the periodized sheet row from lifts separated by D on both sides. -/
theorem two_arcs (g t z p m : ℚ) (hg : 0≤g) (hp : p≤z) (hm : m≤z)
    (hz : (1-t)*z=t) (ht : 0≤1-t) :
    (1-t)*(g*(1+p+m)) ≤ g*(1+t) := by
  nlinarith only [mul_nonneg (mul_nonneg ht hg) (sub_nonneg.mpr hp),
    mul_nonneg (mul_nonneg ht hg) (sub_nonneg.mpr hm), congrArg (g*·) hz]
theorem weighted_local_gap (e c : ℚ) (hmain : 1/20000≤e)
    (hpert : c≤1/50000) : 1/100000 < e-c := by linarith
theorem reserve (j : ℚ) (hj : 200000 ≤ j) :
    2000*1000*(2*j+3)^2 ≤ 1999*1001*(2*j+1)^2 := by
  nlinarith only [sq_nonneg (j-200000), hj]
theorem location_sum :
    (16:ℚ)*50*(10^5*(1+4*10^6)^3)*(2000*400001^2) < (2:ℚ)^199 := by norm_num
theorem doubly_project {M : Type*} [AddCommGroup M]
    (s t : M →+ M) (x y v : M) (h : x+y=v) (hs : s v=-v) (ht : t v=-v) :
    (x-s x-t x+s (t x))+(y-s y-t y+s (t y)) = v+v+v+v := by
  calc _ = (x+y)-s (x+y)-t (x+y)+s (t (x+y)) := by simp only [map_add]; abel
       _ = _ := by rw [h, hs, ht, map_neg, hs]; abel
#print axioms thin
#print axioms pooled
#print axioms plane_arc
#print axioms plane_origin
#print axioms two_arcs
#print axioms weighted_local_gap
#print axioms reserve
#print axioms location_sum
#print axioms doubly_project
end D06Square127
