import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-! The literal four-dimensional polynomial radial identity,
with the three native adjoint colour coordinates. This is
the formal finite jet identity behind Fields(1), not a new
classical quotient or a claim of a global radial gauge. -/
noncomputable section
open scoped BigOperators
namespace WeightTurn
open MvPolynomial
abbrev JetPoly432:=MvPolynomial (Fin 4) ℂ
abbrev JetVector432:=Fin 3→JetPoly432
def actualOldJetCross432(a b:JetVector432)(c:Fin 3):JetPoly432:=
  if c=0 then a 1*b 2-a 2*b 1 else if c=1 then a 2*b 0-a 0*b 2 else a 0*b 1-a 1*b 0

def actualOldJetCurvature432(A:Fin 4→JetVector432)(ρ μ:Fin 4)(c:Fin 3):JetPoly432:=
  pderiv ρ (A μ c)-pderiv μ (A ρ c)+actualOldJetCross432 (A ρ) (A μ) c

def actualOldRadialJet432(A:Fin 4→JetVector432):Prop:=
  ∀c:Fin 3,∑ρ:Fin 4,(X ρ:JetPoly432)*A ρ c=0

theorem actualOldRadialJetDerivative432(A:Fin 4→JetVector432)(h:actualOldRadialJet432 A)
    (μ:Fin 4)(c:Fin 3):
    (∑ρ:Fin 4,(X ρ:JetPoly432)*pderiv μ (A ρ c))= -A μ c:=by
  have he:=congrArg (pderiv μ) (h c)
  rw [map_sum,map_zero] at he
  simp only [pderiv_mul,Finset.sum_add_distrib,pderiv_X,Pi.single_apply] at he
  have h0:(∑i:Fin 4,(if i=μ then (1:JetPoly432) else 0)*A i c)=A μ c:=by
    simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [h0] at he
  exact eq_neg_of_add_eq_zero_right he

theorem actualOldRadialJetCrossZero432(A:Fin 4→JetVector432)(h:actualOldRadialJet432 A)
    (μ:Fin 4)(c:Fin 3):
    ∑ρ:Fin 4,(X ρ:JetPoly432)*actualOldJetCross432 (A ρ) (A μ) c=0:=by
  have hp (a b:Fin 3):(∑ρ:Fin 4,(X ρ:JetPoly432)*(A ρ a*A μ b))=0:=by
    simp_rw [←mul_assoc,←Finset.sum_mul]
    rw [h a,zero_mul]
  fin_cases c <;> simp [actualOldJetCross432,mul_sub,Finset.sum_sub_distrib,hp]

theorem actualOldRadialJetCurvature432(A:Fin 4→JetVector432)(h:actualOldRadialJet432 A)
    (μ:Fin 4)(c:Fin 3):
    ∑ρ:Fin 4,(X ρ:JetPoly432)*actualOldJetCurvature432 A ρ μ c=
      (∑ρ:Fin 4,(X ρ:JetPoly432)*pderiv ρ (A μ c))+A μ c:=by
  simp only [actualOldJetCurvature432,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [actualOldRadialJetDerivative432 A h,actualOldRadialJetCrossZero432 A h]
  ring

/-- Any fixed literal colour structure constants, including the iPauli
normalization. No identification of conventions is used. -/
theorem actualOldRadialJetAnyBracketZero432
    (A:Fin 4→JetVector432)(h:actualOldRadialJet432 A)
    (K:Fin 3→Fin 3→Fin 3→ℂ) (μ:Fin 4)(c:Fin 3):
    (∑ρ:Fin 4,(X ρ:JetPoly432)*
      (∑a:Fin 3,∑b:Fin 3,C (K a b c)*A ρ a*A μ b))=0:=by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro a ha
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro b hb
  have hp : (∑ρ:Fin 4,(X ρ:JetPoly432)*
      (C (K a b c)*A ρ a*A μ b)) =
      C (K a b c)*(∑ρ:Fin 4,(X ρ:JetPoly432)*A ρ a)*A μ b:=by
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ρ hρ
    ring
  rw [hp,h a,mul_zero,zero_mul]

end WeightTurn
#print axioms WeightTurn.actualOldRadialJetDerivative432
#print axioms WeightTurn.actualOldRadialJetCrossZero432
#print axioms WeightTurn.actualOldRadialJetCurvature432
#print axioms WeightTurn.actualOldRadialJetAnyBracketZero432
