import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- Finite algebra of the R187 actual-loop matches, not an axiom
   or formalization of the signed measure or its scaling limit. -/
namespace D06RootedLoopMatching187

theorem adjoint_dot_match (p q d : ℚ) :
    ((4*(p*q+d)^2-1)-(4*(p*q-d)^2-1))/64 = p*q*(d/4) := by ring

theorem chord_deficit_match (p q d dp dq : ℚ)
    (hp : 1-p=dp/2) (hq : 1-q=dq/2) :
    d-p*q*d=(dp/2+p*dq/2)*d := by
  calc
    _ = ((1-p)+p*(1-q))*d := by ring
    _ = _ := by rw [hp,hq]; ring

abbrev Vec3 := ℚ × ℚ × ℚ
def dot (a b : Vec3) : ℚ :=
  a.1*b.1+a.2.1*b.2.1+a.2.2*b.2.2
def cross (a b : Vec3) : Vec3 :=
  (a.2.1*b.2.2-a.2.2*b.2.1,
   a.2.2*b.1-a.1*b.2.2,
   a.1*b.2.1-a.2.1*b.1)

theorem nested_contact_match (p q r h : Vec3) :
    dot (cross p (cross q r)) h = dot p r * dot q h-dot p q * dot r h := by
  rcases p with ⟨px,py,pz⟩
  rcases q with ⟨qx,qy,qz⟩
  rcases r with ⟨rx,ry,rz⟩
  rcases h with ⟨hx,hy,hz⟩
  simp only [dot,cross]
  ring

theorem motion_trace_sign (g s d : ℚ) :
    4*(g-s*d)^2-1-(4*g^2-1) = -8*s*g*d+4*s^2*d^2 := by ring

theorem quartic_loop_product_error (p q dp dq : ℚ) :
    (p+dp)*(q+dq)-p*q=dp*q+p*dq+dp*dq := by ring

theorem signed_predictor_split (d j t c₁ c₂ d₀ j₀ c₁₀ c₂₀ : ℚ) :
    (8*(d+d₀)+8*(j+j₀)+8*(c₁+c₁₀)+8*(c₂+c₂₀)+t)
      -(8*d₀+8*c₁₀+8*c₂₀)
      =8*d+8*(j+j₀)+8*c₁+8*c₂+t := by ring

theorem each_side_mixed_window (r η : ℚ) :
    (r^4+η)*(r^8+η)=r^12+η*(r^4+r^8)+η^2 := by ring

#print axioms adjoint_dot_match
#print axioms chord_deficit_match
#print axioms nested_contact_match
#print axioms motion_trace_sign
#print axioms quartic_loop_product_error
#print axioms signed_predictor_split
#print axioms each_side_mixed_window
end D06RootedLoopMatching187
