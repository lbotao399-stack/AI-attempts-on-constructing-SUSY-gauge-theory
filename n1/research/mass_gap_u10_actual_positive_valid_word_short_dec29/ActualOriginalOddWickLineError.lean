import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
noncomputable section
namespace XuGap
/-- Four-letter actual free covariance product bound under the
original uniform separated covariance comparison. Multiplication has
no extra lattice spacing loss after each literal line normalization. -/
theorem actualOddWickProductError2 (a b x y:ℂ) (r d:ℝ)
    (hr:0≤r) (hd:0≤d) (ha:‖a-x‖≤d) (hb:‖b-y‖≤d)
    (hx:‖x‖≤r) (hy:‖y‖≤r):
    ‖a*b-x*y‖≤d*(2*r+d):=by
  have hB:‖b‖≤r+d:=by
    calc
      ‖b‖=‖(b-y)+y‖:=by ring_nf
      _≤‖b-y‖+‖y‖:=norm_add_le _ _
      _≤r+d:=by linarith
  rw [show a*b-x*y=(a-x)*b+x*(b-y) by ring]
  calc
    _≤‖(a-x)*b‖+‖x*(b-y)‖:=norm_add_le _ _
    _=‖a-x‖*‖b‖+‖x‖*‖b-y‖:=by rw [norm_mul,norm_mul]
    _≤d*(r+d)+r*d:=add_le_add (mul_le_mul ha hB (norm_nonneg _) hd)
      (mul_le_mul hx hb (norm_nonneg _) hr)
    _=d*(2*r+d):=by ring
theorem actualOddWickProductError4 (a b c d x y z w:ℂ) (r e:ℝ)
    (hr:0≤r) (he:0≤e)
    (ha:‖a-x‖≤e) (hb:‖b-y‖≤e) (hc:‖c-z‖≤e) (hd:‖d-w‖≤e)
    (hx:‖x‖≤r) (hy:‖y‖≤r) (hz:‖z‖≤r) (hw:‖w‖≤r):
    ‖a*b*c*d-x*y*z*w‖≤(e*(2*r+e))*(2*(r*r)+e*(2*r+e)):=by
  have h1:=actualOddWickProductError2 a b x y r e hr he ha hb hx hy
  have h2:=actualOddWickProductError2 c d z w r e hr he hc hd hz hw
  have h3:‖x*y‖≤r*r:=by rw [norm_mul];exact mul_le_mul hx hy (norm_nonneg _) hr
  have h4:‖z*w‖≤r*r:=by rw [norm_mul];exact mul_le_mul hz hw (norm_nonneg _) hr
  have h:=actualOddWickProductError2 (a*b) (c*d) (x*y) (z*w) (r*r) (e*(2*r+e))
    (mul_nonneg hr hr) (mul_nonneg he (by linarith)) h1 h2 h3 h4
  simpa only [mul_assoc] using h
#print axioms actualOddWickProductError2
#print axioms actualOddWickProductError4
end XuGap
