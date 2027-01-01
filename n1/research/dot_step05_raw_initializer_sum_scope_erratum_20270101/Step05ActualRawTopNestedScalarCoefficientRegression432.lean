import Step05ActualRawTopPhysicalScalarCoefficient432

set_option autoImplicit false
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators

/-- Regression for the exact nested RAW site/positive face/color
shape of actualRawTopDirectWilsonC4_432. Explicit parentheses
keep the color half-square INSIDE color sum and chord quartic
INSIDE the physical-face sum. No hidden implicit a,p,x. -/
theorem rawTopNestedWilsonC4Regression432 {X P:Type*}
    [Fintype X][Fintype P]
    (F:X→P→ℕ→Fin 3→ℝ)(hF:∀x p a,F x p 0 a=0):
    (∑x:X,∑p:P,rawTopPhysicalWilsonHalfCoeff432 (F x p) 4)=
      ∑x:X,∑p:P,
        ((∑a:Fin 3,(F x p 1 a*F x p 3 a+(1/2:ℝ)*(F x p 2 a)^2))+
          (1/8:ℝ)*(∑a:Fin 3,(F x p 1 a)^2)^2):=by
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro p hp
  exact rawTopPhysicalWilsonHalfFour432 (F x p) (hF x p)

/-- Regression for the literal nested actual raw ell square
part of BaseC4. The half-square is not a free color term. -/
theorem rawTopNestedEllC4Regression432 {X P:Type*}
    [Fintype X][Fintype P]
    (E:X→P→ℕ→Fin 3→ℝ)(hE:∀x p a,E x p 0 a=0):
    (∑x:X,∑p:P,rawTopPhysicalColorSquareCoeff432 (E x p) 4/2)=
      ∑x:X,∑p:P,∑a:Fin 3,
        (E x p 1 a*E x p 3 a+(1/2:ℝ)*(E x p 2 a)^2):=by
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro p hp
  exact rawTopPhysicalColorSquareFour432 (E x p) (hE x p)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNestedWilsonC4Regression432
#print axioms Step17Source.Occupied.Marked.rawTopNestedEllC4Regression432
#check @Step17Source.Occupied.Marked.rawTopNestedWilsonC4Regression432
#check @Step17Source.Occupied.Marked.rawTopNestedEllC4Regression432
