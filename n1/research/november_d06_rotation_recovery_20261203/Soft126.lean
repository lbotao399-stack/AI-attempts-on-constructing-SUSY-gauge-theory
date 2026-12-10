import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace D06R126Soft

-- Two genuine conditional expectations are idempotents, not commuting projectors.
theorem proj_square_left {S : Type*} [Ring S] (p q : S)
    (hp : p*p=p) (hq : q*q=q) :
    p*(p+q-1)^2 = p*q*p := by
  have e : (p+q-1)^2 = p*q+q*p-p-q+1 := by
    calc _ = p*p+p*q+q*p+q*q-p-p-q-q+1 := by noncomm_ring
         _ = _ := by rw [hp,hq]; abel
  rw [e]
  calc _ = p*p*q+p*q*p-p*p-p*q+p := by noncomm_ring
       _ = _ := by rw [hp]; abel

theorem proj_square_right {S : Type*} [Ring S] (p q : S)
    (hp : p*p=p) (hq : q*q=q) :
    (p+q-1)^2*p = p*q*p := by
  have e : (p+q-1)^2 = p*q+q*p-p-q+1 := by
    calc _ = p*p+p*q+q*p+q*q-p-p-q-q+1 := by noncomm_ring
         _ = _ := by rw [hp,hq]; abel
  rw [e]
  calc _ = p*q*p+q*(p*p)-p*p-q*p+p := by noncomm_ring
       _ = _ := by rw [hp]; abel

theorem square_restrict {S : Type*} [Ring S] (p q : S)
    (hp : p*p=p) (hq : q*q=q) :
    p*(p+q-1)^2 = (p+q-1)^2*p :=
  (proj_square_left p q hp hq).trans (proj_square_right p q hp hq).symm

theorem canonical_price (u h g δ : ℝ) (hu : 0 < u) (hh : 0 ≤ h)
    (hd : δ < 1) (hcs : u^2 ≤ h*g) (hg : g ≤ u/(1-δ)) :
    u ≤ h/(1-δ) := by
  have hn : 0 < 1-δ := sub_pos.mpr hd
  have key := hcs.trans (mul_le_mul_of_nonneg_left hg hh)
  rw [← mul_div_assoc] at key
  have k := (le_div_iff₀ hn).mp key
  apply (le_div_iff₀ hn).mpr
  apply le_of_mul_le_mul_right (a:=u)
  · nlinarith only [k]
  · exact hu

theorem kernel_bound (x g : ℝ) (hx : 0 ≤ x) (h1 : g ≤ 1) (h2 : g*x ≤ 1) :
    g ≤ 2/(1+x) := by
  apply (le_div_iff₀ (by linarith : 0 < 1+x)).mpr
  nlinarith

theorem packet_sewing (a b c d t u : ℝ) : (a-b)^2*t+(c-d)^2*u =
    (a*a-a*b-b*a+b*b)*t+(c*c-c*d-d*c+d*d)*u := by ring

theorem packet_positive (a b t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    0 ≤ t*a^2+u*b^2 := by positivity

#print axioms proj_square_left
#print axioms proj_square_right
#print axioms square_restrict
#print axioms canonical_price
#print axioms kernel_bound
#print axioms packet_sewing
#print axioms packet_positive
end D06R126Soft
