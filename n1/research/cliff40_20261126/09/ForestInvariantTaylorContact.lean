import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Cliff40ForestInvariantTaylorContact

def zeros (i l : ℕ) : ℕ := (if i=0 then 1 else 0)+(if l=0 then 1 else 0)
def dev (i j l d : ℕ) : ℕ := (i-1)+j+(l-1)+d

theorem degree_identity (i j l d : ℕ) : dev i j l d + 2 = i+j+l+d+zeros i l := by
  unfold dev zeros
  by_cases hi:i=0 <;> by_cases hl:l=0 <;> simp [hi,hl] <;> omega

theorem extra_groups (z c : ℕ) (hc:c≤2) (hz:2<z) (ha:z≤2+c)
    (he:∃ k, z=c+2*k) : (z=3 ∧ c=1) ∨ (z=4 ∧ c=2) := by
  obtain ⟨k,hk⟩:=he
  omega

theorem extra_power (e s : ℝ) (he:0≤e) (hs:0≤s) (hs1:s≤1) :
    e^2*s^2 ≤ e^2*s := by
  have h : s*s≤1*s:=mul_le_mul_of_nonneg_right hs1 hs
  nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg e)]

theorem exact_reference {R : Type*} [CommRing R] (u v z : R) (h:u*v=1) : u*(v*z)=z := by rw [←mul_assoc,h,one_mul]

#print axioms degree_identity
#print axioms extra_groups
#print axioms extra_power
#print axioms exact_reference
end Cliff40ForestInvariantTaylorContact
