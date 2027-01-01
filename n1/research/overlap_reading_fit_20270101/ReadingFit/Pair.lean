import ReadingFit.Missing

/-! Transport of a genuine alternating two-slot coefficient. Projection acts on both entries. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

def alternating (x y : Atom → ℂ) : ArrayRow
  | [p,q] => x p * y q - x q * y p
  | _ => 0

theorem alternating_swap (x y : Atom → ℂ) (p q : Atom) :
    alternating x y [q,p] = -alternating x y [p,q] := by
  simp [alternating]

theorem alternating_turn (x y : Atom → ℂ) :
    rho (alternating x y) = alternating (twist x) (twist y) := by
  funext l
  match l with
  | [] | [_] | _::_::_::_ => simp [rho_at,alternating]
  | [p,q] => simp [rho_at,alternating,phase,twist]; ring

theorem pair_test (P : Symbol) (x y : Atom → ℂ) (p q : Atom) :
    tensor P (alternating x y) [p,q] =
      alternating (slot P x) (slot P y) [p,q] := by
  have b (a : Atom) :
      tensor P (fixFirst a (alternating x y)) [q] = x a * slot P y q - slot P x q * y a := by
    change slot P (fun t => x a * y t - x t * y a) q = _
    rw [show (fun t => x a * y t - x t * y a) = x a • y - y a • x by
      funext t; simp [mul_comm],map_sub,map_smul,map_smul]
    simp [mul_comm]
  rw [test_cons]
  simp_rw [b]
  rw [show (fun a => x a * slot P y q - slot P x q * y a) =
      slot P y q • x - slot P x q • y by funext t; simp [mul_comm],
      map_sub,map_smul,map_smul]
  simp [alternating,mul_comm]

end ReadingFit

#print axioms ReadingFit.alternating_swap
#print axioms ReadingFit.alternating_turn
#print axioms ReadingFit.pair_test
