import FdSharpTransport
import FdBuildEnd
import FdEnd

/-!
# Recover the operator adjoints and translations from scalar identities
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
open InsertionEstimate
namespace FieldReconstruction
variable {T : Theory}

open GoT.Point
variable {S : MatrixForm T} {F : OperatorField T}

theorem operator_star (r : Represents T S F) (a : MatrixStar S) : Adjoints (withField T F) := by
  intro V f g j v w
  have p := a V f g j v w
  rw [r,r,inner_conj_symm] at p
  exact p

theorem operator_move (r : Represents T S F) (p : ∀ x, Preserves S x) :
    Translations (withField T F) := by
  intro V y h h' j v
  have eq : h' = tr y h := by
    ext x
    simpa only [tr,SchwartzMap.compSubConstCLM_apply,sub_add_cancel] using j (x-y)
  change T.U.trans y (F V h v) = (F V h' (T.U.move y v) : T.H)
  rw [eq]
  refine congrArg (fun z : T.U.smooth => (z : T.H))
    (show T.U.move y (F V h v) = F V (tr y h) (T.U.move y v) from ?_)
  apply Move.ext_weak T.U
  intro w
  have a := p y V h v (T.U.move (-y) w)
  rw [moved_sum,add_neg_cancel,moved_zero,r,r] at a
  change ⟪(w : T.H),T.U.trans y (F V h v)⟫_ℂ = _
  rw [Move.inner_trans]
  exact a.symm

#print axioms FieldReconstruction.operator_star
#print axioms FieldReconstruction.operator_move
end FieldReconstruction
