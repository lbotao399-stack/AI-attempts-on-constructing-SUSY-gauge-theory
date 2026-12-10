import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace D06R126Strand

theorem self_cheap (s t : ℝ) (hs : 0≤s) (ht : 0≤t) :
    (min s t)^2 ≤ s*t := by
  rcases le_total s t with h|h
  · rw [min_eq_left h,pow_two]; exact mul_le_mul_of_nonneg_left h hs
  · rw [min_eq_right h,pow_two]; exact mul_le_mul_of_nonneg_right h ht

-- Applies both to the cheap self-square and to the cross via Cauchy.
theorem sixteen (A B m n s t x : ℝ) (ha:0≤A) (hb:0≤B)
    (hm:0≤m) (hn:0≤n) (ht:0≤t)
    (hp:4*s≤A*m) (hq:4*t≤B*n) (hx:x^2≤s*t) :
    x ≤ (A+B)*(m+n)/16 := by
  have hmul := mul_le_mul hp hq (by linarith : 0≤4*t) (mul_nonneg ha hm)
  have hab : 4*A*B≤(A+B)^2 := by nlinarith [sq_nonneg (A-B)]
  have hmn : 4*m*n≤(m+n)^2 := by nlinarith [sq_nonneg (m-n)]
  have h4 := mul_le_mul hab hmn (by positivity) (sq_nonneg (A+B))
  have h0 : 0≤(A+B)*(m+n) := mul_nonneg (by linarith) (by linarith)
  have hsq : (16*x)^2 ≤ ((A+B)*(m+n))^2 := by nlinarith only [hx,hmul,h4]
  by_contra! h
  have h' : (A+B)*(m+n)<16*x := by linarith
  have hz := mul_lt_mul_of_pos_right h' (show 0<(16*x)+(A+B)*(m+n) by linarith)
  nlinarith only [hsq,hz]

theorem band_self_gap (b a J : ℝ) (ha : 0≤a) (hb:a≤b) (hj:b-a≤J) :
    b^2-a^2≤J*(b+a) := by
  nlinarith [mul_le_mul_of_nonneg_right hj (show 0≤b+a by linarith)]
theorem band_cross_gap (b a d c J : ℝ) (ha:0≤a) (hd:0≤d)
    (h1:b-a≤J) (h2:d-c≤J) : b*d-a*c≤J*(d+a) := by
  nlinarith [mul_le_mul_of_nonneg_right h1 hd,mul_le_mul_of_nonneg_left h2 ha]

theorem high_fee (d J : ℕ) (h:J≤d) :
    (J+1)^2+((d+1)^2-(J+1)^2)=(d+1)^2 := by
  have h2 : (J+1)^2≤(d+1)^2 := by gcongr
  omega

theorem cold_floor (a b ga gb h t : ℕ) (h0 : 2*h≤t)
   (ha : (a<h ∧ ga=0) ∨ ga=a) (hb : (b<h ∧ gb=0) ∨ gb=b)
   (hc : ga+gb<t) : a+b<t+h := by
  rcases ha with h1|h1 <;> rcases hb with h2|h2 <;> omega

theorem base_gate :
  (64320:ℚ)*(796/10000000+1/1000000000)/16 < 3208/10000 := by norm_num
theorem enhanced_gate :
    ((145:ℚ)*(199/10)^2+16*(199/10))*(964/10000000+1/1000000000)/16 <349/1000 := by norm_num
theorem far_gate :
    ((964/10000000:ℚ)+1/1000000000)/8<1/2800 := by norm_num
theorem growth_cap : (20:ℚ)*(964/10000000+1/1000000000)+1/1000 < 3/100 := by norm_num
theorem hard_width (W eps : ℝ) (hW:0≤W) (h:eps^2≤W^2) :
    W*eps^2 ≤ W^3 := by nlinarith [mul_le_mul_of_nonneg_left h hW]

#print axioms self_cheap
#print axioms sixteen
#print axioms band_self_gap
#print axioms band_cross_gap
#print axioms high_fee
#print axioms cold_floor
#print axioms base_gate
#print axioms enhanced_gate
#print axioms far_gate
#print axioms growth_cap
#print axioms hard_width

end D06R126Strand
