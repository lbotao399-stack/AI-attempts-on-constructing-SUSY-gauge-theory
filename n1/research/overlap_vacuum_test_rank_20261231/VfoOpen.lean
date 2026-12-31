import VfoClaim

/-!
# Continue a zero from the intersection of two open Euclidean time orders
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace VacuumTestsFree

open SmoothProfiles LevelReadings
open Function
open LatticeDag.Split
variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}
variable {U V : Label} {m n : ℕ} {w : Window}

theorem pair_order {x : Fin 2 → E4} (h : x 0 0 < x 1 0) :
    ∀ i j, i < j → x i 0 < x j 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact h

theorem pair_injective {x : Fin 2 → E4} (h : x 0 0 < x 1 0) : Injective x := by
  intro i j e
  rcases lt_trichotomy i j with a | a | a
  · exact absurd (pair_order h _ _ a) (by rw [e];exact lt_irrefl _)
  · exact a
  exact absurd (pair_order h _ _ a) (by rw [e];exact lt_irrefl _)

theorem overlap_zero (b : Built S G o M) (R : E4 → E4) (c : Continuous R) (z : R 0 = 0)
    {y : E4} (p : 0 < y 0) (q : 0 < R y 0)
    (e : ∀ (W : Label) (x : Fin 2 → E4), x 0 0 < x 1 0 →
      R (x 0) 0 < R (x 1) 0 → G 2 x ![V,W] = 0) : First G V := by
  let D := {x : Fin 2 → E4 | x 0 0 < x 1 0} ∩
    {x : Fin 2 → E4 | R (x 0) 0 < R (x 1) 0}
  have op : IsOpen D := IsOpen.inter (isOpen_lt (by fun_prop) (by fun_prop))
    (isOpen_lt (by fun_prop) (by fun_prop))
  have m : ![(0:E4),y] ∈ D := by
    change (0:E4) 0 < y 0 ∧ R 0 0 < R y 0
    simpa [z] using And.intro p q
  intro W x hx
  rw [← b.value _ _ x (pair_order hx)]
  refine zero_of_open (b.continues 2 ![V,W]).1 op m (pair_order m.1) ?_ (pair_order hx)
  intro u hu
  rw [b.value _ _ _ (pair_order hu.1)]
  exact e W u hu.1 hu.2

#print axioms VacuumTestsFree.pair_order
#print axioms VacuumTestsFree.pair_injective
#print axioms VacuumTestsFree.overlap_zero
end VacuumTestsFree
