import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace D06R127Ward

/-- Extra hard node: multiplying an even Stieltjes remainder by x is harmless. -/
theorem pivot_ratio {s x t : ℝ} (hs : 0 ≤ s) (hx : 0 < x) (hxt : x ≤ t) :
    x / (s+x) ≤ t / (s+t) := by
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith [mul_nonneg hs (sub_nonneg.mpr hxt)]

theorem node_ratio {Z s x t : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x)
    (ht : t < Z) (hxz : x ≤ t) :
    (Z-x)/(s+Z) ≤ (Z/(Z-t))*((Z-t)/(s+Z)) := by
  have hz : 0 < s+Z := by linarith
  have hzt : Z-t ≠ 0 := by linarith
  calc
    _ ≤ Z/(s+Z) := (div_le_div_iff_of_pos_right hz).mpr (by linarith)
    _ = _ := by field_simp

/-- sinh(h)^2=s(1+s/4), s=(1-q)^2/q, q=exp(-h). -/
theorem sinh_symbol (q : ℝ) (hq : q ≠ 0) :
    ((1/q-q)/2)^2 = ((1-q)^2/q)*(1+(1-q)^2/q/4) := by
  field_simp; ring

theorem residue_weight (s x f : ℝ) (hs : 0 ≤ s) :
   (x*(1-x/4)*f/(1+s/4))*(s*(1+s/4))=x*(1-x/4)*f*s := by
  have h : 1+s/4 ≠ 0 := by linarith
  field_simp

/-- Local/contact and paid shear need not have the sign of the filtered self. -/
theorem absolute_debt {a b g : ℝ} (hg : 0 ≤ g) :
    abs (abs (b-(a+g))-g) ≤ |b|+|a| := by
  rw [abs_sub_comm b (a+g)]
  have h₁ : (a+g)-b = g+(a-b) := by ring
  rw [h₁]
  calc
    _ = abs (abs (g+(a-b))-abs g) := by rw [abs_of_nonneg hg]
    _ ≤ |(g+(a-b))-g| := abs_abs_sub_abs_le_abs_sub _ _
    _ = |a-b| := by ring_nf
    _ ≤ |a|+|b| := abs_sub _ _
    _ = |b|+|a| := add_comm _ _

theorem positive_debt {a b g : ℝ} (hg : 0 ≤ g) :
    max (b-(a+g)) 0 ≤ |b|+|a| := by
  apply max_le
  · linarith [le_abs_self b, neg_abs_le a]
  · positivity

/-- Spectral norm replacement works equally for fixed or selected eigenpair masks. -/
theorem flux_price {E : Type*} [SeminormedAddCommGroup E] (a c : E) :
    |‖a+c‖-‖a‖| ≤ ‖c‖ := by
  simpa only [add_sub_cancel_left] using abs_norm_sub_norm_le (a+c) a

theorem low_price {n t g w b : ℝ} (hn : 0 ≤ n) (hg : 0 ≤ g)
    (ht : 0 ≤ t) (htg : t ≤ g) (h : n*g^2 ≤ w^2*b) :
    n*t^2 ≤ w^2*b := by
  have hh : t^2 ≤ g^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr htg) (by linarith : 0 ≤ g+t)]
  exact le_trans (mul_le_mul_of_nonneg_left hh hn) h

theorem high_price {h w b : ℝ} (hh : 0 < h) (hb : w^3 ≤ b*h^2) :
    w^2/h^2*w^3 ≤ w^2*b := by
  have hd : 0 < h^2 := sq_pos_of_pos hh
  calc
    _ = w^2 * (w^3/h^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hd).mpr hb) (sq_nonneg _)

#print axioms pivot_ratio
#print axioms node_ratio
#print axioms sinh_symbol
#print axioms residue_weight
#print axioms absolute_debt
#print axioms positive_debt
#print axioms flux_price
#print axioms low_price
#print axioms high_price
end D06R127Ward
