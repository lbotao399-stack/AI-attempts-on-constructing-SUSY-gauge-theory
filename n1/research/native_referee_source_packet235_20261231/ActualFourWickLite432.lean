import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! Actual ordered four-letter normal Wick recurrence used in
the calibration's two-site minimal B and F-X point reads.
Color-diagonal arbitrary covariance; no same-slot pairing.
No analytic covariance or whole Raw conversion assumed. -/
namespace ActualFourWickLite432
open scoped BigOperators
noncomputable section

structure Tag where
  slot : Fin 2
  odd : Bool
  flavor : Fin 4
  color : Fin 3

abbrev Cov := Fin 4 → Fin 4 → ℂ

def Wick (G F : Cov) : ℕ → List Tag → ℂ
  | 0,l => if l.isEmpty then 1 else 0
  | _+1,[] => 1
  | n+1,p::ps => ∑ i : Fin ps.length,
      let q := ps.get i
      if p.slot≠q.slot ∧ p.odd=q.odd ∧ p.color=q.color then
        (if p.odd then (-1:ℂ)^((ps.take i.val).filter fun r=>r.odd).length else 1) *
        (if p.odd then G p.flavor q.flavor else F p.flavor q.flavor) *
        Wick G F n (ps.take i.val++ps.drop (i.val+1))
      else 0

def oddTag (j : Fin 2) (a : Fin 4) (c : Fin 3) : Tag := ⟨j,true,a,c⟩
def evenTag (j : Fin 2) (a : Fin 4) (c : Fin 3) : Tag := ⟨j,false,a,c⟩

theorem four_odd (G F : Cov) (a b c d : Fin 4) (u v : Fin 3) :
    Wick G F 4 [oddTag 0 a u,oddTag 0 b u,oddTag 1 c v,oddTag 1 d v]=
      if u=v then -G a c*G b d+G a d*G b c else 0 := by
  classical
  by_cases h:u=v <;>
    simp [Wick,oddTag,Fin.sum_univ_succ,h]

theorem four_mixed (G F : Cov) (a b c d : Fin 4) (u v : Fin 3) :
    Wick G F 4 [evenTag 0 a u,oddTag 0 b u,evenTag 1 c v,oddTag 1 d v]=
      if u=v then F a c*G b d else 0 := by
  classical
  by_cases h:u=v <;>
    simp [Wick,evenTag,oddTag,Fin.sum_univ_succ,h]

theorem B_color (G F : Cov) (a b c d : Fin 4) :
    (∑ u:Fin 3,∑ v:Fin 3,
      Wick G F 4 [oddTag 0 a u,oddTag 0 b u,oddTag 1 c v,oddTag 1 d v])=
       3*(-G a c*G b d+G a d*G b c) := by
  simp [four_odd,Finset.mem_univ,nsmul_eq_mul]
  ring

theorem FX_color (G F : Cov) (a b c d : Fin 4) :
    (∑ u:Fin 3,∑ v:Fin 3,
      Wick G F 4 [evenTag 0 a u,oddTag 0 b u,evenTag 1 c v,oddTag 1 d v])=
       3*(F a c*G b d) := by
  simp [four_mixed,Finset.mem_univ,nsmul_eq_mul]

end
end ActualFourWickLite432

#print axioms ActualFourWickLite432.four_odd
#print axioms ActualFourWickLite432.four_mixed
#print axioms ActualFourWickLite432.B_color
#print axioms ActualFourWickLite432.FX_color
