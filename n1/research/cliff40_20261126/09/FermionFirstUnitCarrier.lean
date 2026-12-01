import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
namespace FermionFirstUnitCarrier
open scoped BigOperators
section Ring
variable {R : Type*} [Ring R]
theorem dual_transport (b bt c j : R)
    (h : bt*c=c*b) (hj : j*c=1) (hc : c*j=1) :
    j*bt=b*j := by
  calc
    _ = (j*bt)*(c*j) := by rw [hc]; noncomm_ring
    _ = j*(bt*c)*j := by noncomm_ring
    _ = j*(c*b)*j := by rw [h]
    _ = _ := by rw [← mul_assoc j c b,hj]; noncomm_ring
theorem covariance_congruence (b bt j g : R)
    (h : j*bt=b*j) (hg : b*b=g) :
    b*j*bt=g*j := by
  calc
    _ = b*(j*bt) := by noncomm_ring
    _ = _ := by rw [h,← mul_assoc,hg]
theorem relative_congruence (b bt r rt j inv : R)
    (h : j*rt=r*j) (hr : r*r=inv) :
    b*r*j*rt*bt=b*inv*j*bt := by
  calc
    _ = b*r*(j*rt)*bt := by noncomm_ring
    _ = b*(r*r)*j*bt := by rw [h]; noncomm_ring
    _ = _ := by rw [hr]
theorem relative_precision (c d j x inv : R)
    (hj : c*j=1) (hx : x=j*d) (hi : (1+x)*inv=1) :
    (c+d)*(inv*j)=1 := by
  calc
    _ = c*(1+x)*inv*j+(d-c*x)*inv*j := by noncomm_ring
    _ = 1 := by
      have hcx : c*x=d := by rw [hx,← mul_assoc,hj,one_mul]
      rw [hcx,sub_self,zero_mul,zero_mul,add_zero]
      rw [mul_assoc c (1+x) inv,hi,mul_one,hj]
end Ring
theorem redundant_pair (g gt : ℝ) (h : gt= -g) :
    -gt/2+g/2=g := by rw [h]; ring
theorem marked_slot_payment (a h c b : ℝ) (n : ℕ)
    (ha : 0 ≤ a) (hh : 0 < h) (hc : 0 ≤ c) (hb : 0 ≤ b) (hab : a ≤ h) :
    c*a^n*b ≤ c*h^(n+1)*(b/h) := by
  have hp := pow_le_pow_left₀ ha hab n
  calc
    _ ≤ c*h^n*b := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hp hc) hb
    _ = _ := by rw [pow_succ]; field_simp
theorem component_root_price (gX gF b h : ℝ)
    (hg : gF≤gX) (hb : 0≤b) (hh : 0<h) :
    gX+(b/h)*gF ≤ gX*(1+b/h) := by
  have ht := mul_le_mul_of_nonneg_left hg (div_nonneg hb hh.le)
  nlinarith
#print axioms dual_transport
#print axioms covariance_congruence
#print axioms relative_congruence
#print axioms relative_precision
#print axioms redundant_pair
#print axioms marked_slot_payment
#print axioms component_root_price
end FermionFirstUnitCarrier
