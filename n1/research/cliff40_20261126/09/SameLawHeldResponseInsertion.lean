import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace SameLawHeldResponseInsertion

-- Formal finite scalar/algebra consequences only; not the lattice conditional law.
theorem held_split {R : Type*} [CommRing R]
    (qinv f t q : R) (g : R) :
    (1-g)*(qinv*f-1)+g*(qinv*q-1)+g*(qinv*(t-q))
    = (1-g)*(qinv*f-1)+g*(qinv*t-1) := by ring

theorem relative_tower {R : Type*} [CommRing R]
    (qinv ef efcold efgood tfgood eg ecold : R)
    (h : ef=efcold+efgood) (hc : efgood=tfgood) (hp : ecold+eg=1) :
    1 + (qinv*efcold-ecold) + (qinv*tfgood-eg)=qinv*ef := by
  rw [h,hc]
  linear_combination -hp

theorem exterior_ratio {K : Type*} [Field K]
    (q0 q a p j : K) (hq0 : q0 ≠ 0) (hq : q ≠ 0) (ha : 1+a ≠ 0) :
    q0⁻¹ * ((q+p+j)/(1+a)-q)
      = q0⁻¹*q*(1+a)⁻¹*(q⁻¹*p-a+q⁻¹*j) := by
  field_simp; ring

theorem inverse_difference {R : Type*} [CommRing R]
    (a b ai bi f g : R) (ha : ai*a=1) (hb : b*bi=1) :
    ai*f-bi*g=ai*(f-g)+(ai-bi)*g ∧ ai-bi=ai*(b-a)*bi := by
  constructor
  · ring
  · calc
      ai-bi = ai*(b*bi)-(ai*a)*bi := by rw [ha,hb]; ring
      _ = ai*(b-a)*bi := by ring

theorem double_cutoff {R : Type*} [CommRing R]
    (qi qci t tc l lc a b p r : R)
    (ht : t-tc = a-p*tc) (hl : l-lc = b-r*lc) :
    qi*(t-l)-qci*(tc-lc)
      = qi*(a-p*tc-b+r*lc)+(qi-qci)*(tc-lc) := by
  calc
    qi*(t-l)-qci*(tc-lc) =
        qi*((t-tc)-(l-lc))+(qi-qci)*(tc-lc) := by ring
    _ = _ := by rw [ht,hl]; ring

theorem mean_cutoff {K : Type*} [Field K]
    (q r c p : K) :
    q=r+(1-p)*c ↔ q-c=r-p*c := by
  constructor <;> intro h <;> linear_combination h

end SameLawHeldResponseInsertion

#print axioms SameLawHeldResponseInsertion.held_split
#print axioms SameLawHeldResponseInsertion.relative_tower
#print axioms SameLawHeldResponseInsertion.exterior_ratio
#print axioms SameLawHeldResponseInsertion.inverse_difference
#print axioms SameLawHeldResponseInsertion.double_cutoff
#print axioms SameLawHeldResponseInsertion.mean_cutoff
