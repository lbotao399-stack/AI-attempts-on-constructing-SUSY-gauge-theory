import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! Exact six-odd-leg chiral pairing in the actual nested SS
word: outer barS spinor plus; inner S spinor minus; B1 two
plus, B2 two minus. The two even curvature legs have their
unique inter-current match. No same-chiral pair is allowed. -/
namespace ActualSixChiralWickLite432
open scoped BigOperators
noncomputable section

abbrev K6 := Fin 6→Fin 6→ℂ

def plusLabel (j:Fin 6):Bool := decide (j=0 ∨ j=2 ∨ j=3)

def colorLabel (j:Fin 6) (c d e:Fin 3):Fin 3 :=
  if j.val<2 then c else if j.val<4 then d else e

def wrec (K:K6) (c d e:Fin 3) : ℕ→List (Fin 6)→ℂ
  | 0,l=>if l.isEmpty then 1 else 0
  | _+1,[]=>1
  | n+1,a::l=>∑ i:Fin l.length,
    if plusLabel a≠plusLabel (l.get i) ∧
       colorLabel a c d e=colorLabel (l.get i) c d e then
      (-1:ℂ)^i.val*K a (l.get i)*wrec K c d e n (l.take i.val++l.drop (i.val+1))
    else 0

def noLocal (K:K6):ℂ :=
  -K 0 1*K 2 4*K 3 5+K 0 1*K 2 5*K 3 4

def singleLocal (K:K6):ℂ :=
  -K 0 4*K 1 2*K 3 5+K 0 4*K 1 3*K 2 5+
   K 0 5*K 1 2*K 3 4-K 0 5*K 1 3*K 2 4

/-- After the unique curvature match, the two current colors
are one c. Six odd pairings split into two none-local and four
single-local; the latter force all three colors equal. -/
theorem six_chiral (K:K6) (c d e:Fin 3) :
    wrec K c d e 6 [0,1,2,3,4,5]=
      (if d=e then noLocal K else 0)+
      (if c=d ∧ c=e then singleLocal K else 0) := by
  classical
  by_cases hcd:c=d <;> by_cases hce:c=e <;> by_cases hde:d=e <;>
    simp_all [wrec,plusLabel,colorLabel,noLocal,singleLocal,Fin.sum_univ_succ] <;> ring

/-- No-local terms have independent current and scalar colors
and factor9. Local terms have exactly one color, factor3. -/
theorem six_chiral_color (K:K6) :
    (∑ c:Fin 3,∑ d:Fin 3,∑ e:Fin 3,wrec K c d e 6 [0,1,2,3,4,5])=
       9*noLocal K+3*singleLocal K := by
  simp_rw [six_chiral]
  simp [Fin.sum_univ_three]
  ring

end
end ActualSixChiralWickLite432

#print axioms ActualSixChiralWickLite432.six_chiral
#print axioms ActualSixChiralWickLite432.six_chiral_color
