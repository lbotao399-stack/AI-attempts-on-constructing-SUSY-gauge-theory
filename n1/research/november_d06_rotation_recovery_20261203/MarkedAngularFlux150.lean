import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Exact finite source-contact and sixth-order native-shift algebra only. 
    No compact Haar integration, matrix spectral regularity or continuum limit is formalized. -/
namespace D06MarkedAngularFlux150

theorem source_profile_block {R : Type*} [Ring R] (D P A YD : R) :
    YD+(D+P)*A-A*(D+P) = YD+(D*A-A*D)+(P*A-A*P) := by
  noncomm_ring

theorem commutator_source_block (h₁ h₂ a : ℚ) :
    h₁*a-a*h₂=(h₁-h₂)*a := by ring

theorem conditional_profile (g div f fp y : ℚ)
    (h : f+fp=y) :
    (g-div-f)-(g-div-y)=fp := by linarith

theorem marked_score (a m c Fpp comm y div : ℚ)
    (ha : a = -div) (hf : Fpp + comm = -y) :
    a*(m-c)+Fpp = -(div*(m-c)+y)-comm := by
  rw [ha]
  linarith

theorem bond_transport (mm m mp bm bp gm gp : ℚ)
    (hbm : bm = (mm+m)/2-gm)
    (hbp : bp = (m+mp)/2-gp) :
    (mp-mm)/2 = bp-bm+(gp-gm) := by
  rw [hbm,hbp]
  ring

theorem flux_contact (b s δ p gp gm : ℚ)
    (ha : δ=b+s) (hp : p=δ+gp-gm) :
    p=b+s+(gp-gm) := by linarith

def d6 (am3 am2 am1 a₁ a₂ a₃ : ℚ) : ℚ :=
  3/4*(a₁-am1)-3/20*(a₂-am2)+1/60*(a₃-am3)

theorem sixth_factor (xm3 xm2 xm1 x₀ x₁ x₂ x₃ : ℚ) :
    d6 xm3 xm2 xm1 x₁ x₂ x₃ =
      23/15*((x₁-xm1)/2)
      -3/10*((x₂-x₀)/2+(x₀-xm2)/2)
      +1/30*((x₃-x₁)/2+(xm1-xm3)/2) := by
  unfold d6
  ring

theorem antisym (xm3 xm2 xm1 x1 x2 x3 : ℚ) :
    d6 xm3 xm2 xm1 x1 x2 x3 = -d6 x3 x2 x1 xm1 xm2 xm3 := by
  unfold d6
  ring

theorem sixth_moments :
    (d6 ((-3:ℚ)^0) ((-2:ℚ)^0) ((-1:ℚ)^0) (1^0) (2^0) (3^0)=0) ∧
    (d6 (-3) (-2) (-1) 1 2 3=1) ∧
    (d6 ((-3:ℚ)^2) ((-2:ℚ)^2) ((-1:ℚ)^2) (1^2) (2^2) (3^2)=0) ∧
    (d6 ((-3:ℚ)^3) ((-2:ℚ)^3) ((-1:ℚ)^3) (1^3) (2^3) (3^3)=0) ∧
    (d6 ((-3:ℚ)^4) ((-2:ℚ)^4) ((-1:ℚ)^4) (1^4) (2^4) (3^4)=0) ∧
    (d6 ((-3:ℚ)^5) ((-2:ℚ)^5) ((-1:ℚ)^5) (1^5) (2^5) (3^5)=0) ∧
    (d6 ((-3:ℚ)^6) ((-2:ℚ)^6) ((-1:ℚ)^6) (1^6) (2^6) (3^6)=0) := by
  norm_num [d6]

theorem near_error_power (eta : ℚ) :
    (2:ℚ)-4/2=0 ∧ 4*(-1/12-eta)+1/3 = -4*eta := by
  constructor <;> ring

theorem far_error_power (eta : ℚ) :
    (-2:ℚ)+6/2=1 ∧ 6*(1/12+eta)+1/3=5/6+6*eta := by
  constructor <;> ring

#print axioms source_profile_block
#print axioms commutator_source_block
#print axioms conditional_profile
#print axioms marked_score
#print axioms bond_transport
#print axioms flux_contact
#print axioms sixth_factor
#print axioms antisym
#print axioms sixth_moments
#print axioms near_error_power
#print axioms far_error_power

end D06MarkedAngularFlux150
