import Mathlib.Tactic.NoncommRing
/-! Projected charge-symmetric Wilson EOM: noncommuting finite block algebra.
The native spin, normalization and true AP Berezin contact data are verified separately. -/
namespace D06R118Proj
variable {R : Type*} [Ring R]

theorem split (k l r : R) :
 k = l*k+(1-l)*k*r+(1-l)*k*(1-r) := by noncomm_ring

theorem left_inner (p l : R) (h : p*l=p) : p*(1-l)=0 := by
 rw [mul_sub,mul_one,h,sub_self]

theorem right_inner (p r : R) (h : r*p=p) : (1-r)*p=0 := by
 rw [sub_mul,one_mul,h,sub_self]

theorem compression (p l r k : R) (h : p*l=p) (h' : r*p=p) :
 (1-p)*((1-l)*k*(1-r))*(1-p)=(1-l)*k*(1-r) := by
 have e1 : (1-p)*(1-l)=(1-l) := by rw [sub_mul,one_mul,left_inner p l h,sub_zero]
 have e2 : (1-r)*(1-p)=(1-r) := by rw [mul_sub,mul_one,right_inner p r h',sub_zero]
 calc
  _ = ((1-p)*(1-l))*k*((1-r)*(1-p)) := by noncomm_ring
  _ = _ := by rw [e1,e2]

theorem projected_assignment (k L E E' L' : R) :
 L*(E*k)+((1-L*E)*k*E')*L'+(1-L*E)*k*(1-E'*L')=k := by noncomm_ring

theorem no_double_step (q u p a : R) (h : q*u*p=0) (ha : p*a=a) :
 q*u*a=0 := by
 calc
  _ = q*u*(p*a) := by rw [ha]
  _ = (q*u*p)*a := by noncomm_ring
  _ = 0 := by rw [h,zero_mul]

theorem projected_eom (l h a s k remn : R) (hk : k=l*a+s*l+remn) :
 k=(l-h)*a+s*(l-h)+remn+(h*a+s*h) := by rw [hk];noncomm_ring

theorem upper_early (q g b p u v : R) (hc : p*u=u*p) (hpq : p*q=0)
 :
 (q-g)*b*p*u*(q-v) = -((q-g)*b*p*u*v) := by
 have hx : p*u*q=0 := by rw [hc,mul_assoc,hpq,mul_zero]
 calc
  _ = (q-g)*b*(p*u*q)-(q-g)*b*p*u*v := by noncomm_ring
  _ = _ := by rw [hx,mul_zero,zero_sub]

theorem upper_late (q g p u b v : R) (hqp : q*p=0) (hgp : g*p=g) :
 (q-g)*p*u*b*(q-v) = -(g*u*b*(q-v)) := by
 rw [sub_mul,hqp,hgp,zero_sub]; noncomm_ring


#print axioms split
#print axioms left_inner
#print axioms right_inner
#print axioms compression
#print axioms projected_assignment
#print axioms no_double_step
#print axioms projected_eom
#print axioms upper_early
#print axioms upper_late
end D06R118Proj
