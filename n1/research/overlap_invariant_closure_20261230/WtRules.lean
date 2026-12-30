import WtStmt

/-!
# Algebraic rules for the compressed polynomial hull
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace InvariantClosure
variable {T : Theory}


variable {E : T.H → T.U.smooth} {z y : T.H →L[ℂ] T.H}

theorem zero_poly (E : T.H → T.U.smooth) : Poly T E 0 :=
  fun _ h _ _ _ _ => h

theorem of_gen (g : Gen T E z) : Poly T E z :=
  fun _ _ h _ _ _ => h z g

theorem add_poly (h : Poly T E z) (k : Poly T E y) : Poly T E (z+y) :=
  fun P a b c d e => c z y (h P a b c d e) (k P a b c d e)

theorem smul_poly (h : Poly T E z) (a : ℂ) : Poly T E (a • z) :=
  fun P b c d e f => e a z (h P b c d e f)

theorem mul_poly (h : Poly T E z) (k : Poly T E y) : Poly T E (z.comp y) :=
  fun P a b c d e => e z y (h P a b c d e) (k P a b c d e)

#print axioms InvariantClosure.zero_poly
#print axioms InvariantClosure.of_gen
#print axioms InvariantClosure.add_poly
#print axioms InvariantClosure.smul_poly
#print axioms InvariantClosure.mul_poly
end InvariantClosure
