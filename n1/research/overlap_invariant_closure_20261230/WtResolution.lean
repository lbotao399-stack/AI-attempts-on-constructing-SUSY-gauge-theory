import WtAmp

/-!
# Resolution of a tuple by the adjoints of its coordinates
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

theorem resolution (x : Tuple H n) :
    ∑ i, (ev i).adjoint (x i) = x := by
  apply ext_inner_left ℂ
  intro y
  rw [inner_sum,PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [ContinuousLinearMap.adjoint_inner_right]; rfl

theorem insert_diag (A : H →L[ℂ] H) (i : Fin n) (v : H) :
    diag n A ((ev i).adjoint v) = (ev i).adjoint (A v) := by
  apply ext_inner_left ℂ
  intro w
  rw [diag_adj,ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.adjoint_inner_left A]
  rfl

def block (F : Tuple H n →L[ℂ] Tuple H n) (i j : Fin n) : H →L[ℂ] H :=
  (ev i).comp (F.comp (ev j).adjoint)

theorem block_apply (F : Tuple H n →L[ℂ] Tuple H n) (i j : Fin n) (x : H) :
    block F i j x = F ((ev j).adjoint x) i := rfl

theorem block_star (F : Tuple H n →L[ℂ] Tuple H n) (i j : Fin n) :
    (block F i j).adjoint = block F.adjoint j i := by
  unfold block
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]
  rfl

#print axioms InvariantClosure.resolution
#print axioms InvariantClosure.insert_diag
#print axioms InvariantClosure.block
#print axioms InvariantClosure.block_apply
#print axioms InvariantClosure.block_star
end InvariantClosure
