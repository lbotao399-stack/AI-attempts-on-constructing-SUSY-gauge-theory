import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace D06BalancedCollar157

theorem posterior_two (s t : ℚ) :
    ((1+s)/2)*((1-t)/2) + ((1-s)/2)*((1+t)/2) = (1-s*t)/2 ∧
    ((1+s)/2)*((1-t)/2) - ((1-s)/2)*((1+t)/2) = (s-t)/2 := by
  constructor <;> ring

theorem two_label_balance (d : ℚ) :
    2*((1+d)/4)^2 + 2*((1-d)/4)^2 = (1+d^2)/4 ∧
    2*(((1+d)/4)^2 - ((1-d)/4)^2) = d/2 := by
  constructor <;> ring

theorem wedge_cross (a b c d : ℚ) :
    (a*d-b*c)^2 = (a^2+b^2)*(c^2+d^2)-(a*c+b*d)^2 := by
  ring

theorem centered_wedge (a b c d : ℚ) :
    (1+a)*(1+d)-(1+b)*(1+c) = (a+d-b-c) + (a*d-b*c) := by
  ring

theorem rank_one_hidden_fixture (s e x₁ x₂ y₁ y₂ : ℚ) :
    (s+e*x₁*y₁)*(s+e*x₂*y₂)-(s+e*x₁*y₂)*(s+e*x₂*y₁) =
      s*e*(x₁-x₂)*(y₁-y₂) := by
  ring

def det3 (a b c d e f g h i : ℚ) : ℚ :=
    a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

theorem three_label_block (q a b c d : ℚ) :
    det3 (q+a) (q+b) (q-a-b)
         (q+c) (q+d) (q-c-d)
         (q-a-c) (q-b-d) (q+a+b+c+d) =
      3*q*((2*a+b)*(c+2*d)-(a+2*b)*(2*c+d)) := by
  unfold det3
  ring

theorem choose_thick_second_singular (k : ℚ) :
    (2:ℚ)*(2+k/2) = 4+k := by ring

#print axioms posterior_two
#print axioms two_label_balance
#print axioms wedge_cross
#print axioms centered_wedge
#print axioms rank_one_hidden_fixture
#print axioms three_label_block
#print axioms choose_thick_second_singular

end D06BalancedCollar157
