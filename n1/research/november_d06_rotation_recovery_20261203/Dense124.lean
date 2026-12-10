import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
namespace Dense124
def ch (w : ℚ) := (w+w⁻¹)/2
theorem gap6 : (3/4)*(ch (221/100)) < 999/1000 := by norm_num [ch]
theorem gap2 : 2*(ch (37/10)-1) < 2 := by norm_num [ch]
theorem edge_form (u v h : ℚ) (hh : 0≤h) : 2*h*u*v ≤ h*u^2+h*v^2 := by
  nlinarith [mul_nonneg hh (sq_nonneg (u-v))]
theorem full_vertex (eps x : ℚ) (hx : x ≤ 2-eps) : 6+x ≤ 8-eps := by linarith
theorem witness_budget (n c b J : ℚ) (hn : b≤n*c) (hJ : n*c≤J) :
    b≤J := hn.trans hJ
theorem hard_cost (l : ℚ) (hl : 7929/10000 ≤ l) : 3/8 < 473/1000*l := by linarith
#print axioms gap6
#print axioms gap2
#print axioms edge_form
#print axioms full_vertex
#print axioms witness_budget
#print axioms hard_cost
end Dense124
