import WtResolution

/-!
# Diagonal commutation checked in each matrix entry
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace InvariantClosure
variable {T : Theory}


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {n : ℕ}
variable [CompleteSpace (Tuple H n)]

variable {F : Tuple H n →L[ℂ] Tuple H n} {A : H →L[ℂ] H}

theorem to_block (h : ∀ v, F (diag n A v) = diag n A (F v)) (i j : Fin n) (x : H) :
    block F i j (A x) = A (block F i j x) := by
  rw [block_apply,← insert_diag,h,diag_eval,block_apply]

theorem of_block (h : ∀ i j, A.comp (block F i j) = (block F i j).comp A)
    (x : Tuple H n) : diag n A (F x) = F (diag n A x) := by
  apply PiLp.ext
  intro i
  change A (ev i (F x)) = ev i (F (diag n A x))
  conv_lhs => rw [← resolution x]
  conv_rhs => rw [← resolution (diag n A x)]
  simp only [map_sum,diag_eval]
  exact Finset.sum_congr rfl fun j _ => DFunLike.congr_fun (h i j) (x j)

#print axioms InvariantClosure.to_block
#print axioms InvariantClosure.of_block
end InvariantClosure
