import ActualPortQuadraticFiniteCollectGeneric432
import ActualPortTripleSum432
namespace Paper
open Finset
open scoped BigOperators
theorem actualPortQuadraticFiniteCollectTriple432 {E A B C p q:Type*}
    [Semiring E][Algebra ℂ E][Fintype A][Fintype B][Fintype C][Fintype p][Fintype q]
    (W:A×B×C→ℂ)(K:A×B×C→p→ℂ)(L:A×B×C→q→ℂ)(g:p→E)(h:q→E):
    (∑a,∑b,∑c,W (a,b,c) • ((∑x,K (a,b,c) x • g x)*(∑y,L (a,b,c) y • h y))) =
      ∑x,∑y,(∑z,W z*K z x*L z y) • (g x*h y):=by
  let F:A×B×C→E:=fun z=>W z • ((∑x,K z x • g x)*(∑y,L z y • h y))
  calc
    _ = ∑z,F z := (actualPortTripleSum432 (A:=A) (B:=B) (C:=C) (E:=E) F).symm
    _ = _ := actualPortQuadraticFiniteCollectGeneric432 (A:=E) (ι:=A×B×C) (p:=p) (q:=q) W K L g h
end Paper
#print axioms Paper.actualPortQuadraticFiniteCollectTriple432
