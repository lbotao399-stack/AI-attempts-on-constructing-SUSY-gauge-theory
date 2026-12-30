import FdSharpRate

/-!
# Time smearing transports the adjoint and spatial covariance to full spacetime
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
variable {A S : MatrixForm T}

theorem smear_star (e : Smears A S) (a : MatrixStar A) : MatrixStar S := by
  intro V f g j v w
  rw [(e V f v w).2,(e (T.star V) g w v).2,← integral_conj]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => a V (tr (-clock t) f) (tr (-clock t) g) ?_ _ _
  exact fun x => j (x - -clock t)

theorem smear_time (e : Smears A S) (s : ℝ) : Preserves S (clock s) := by
  intro V f v w
  rw [(e _ _ _ _).2,(e V f v w).2,← integral_sub_right_eq_self (realSlice A V f v w) s]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  have k : -clock t + clock s = -clock (t-s) := by
    rw [sub_eq_add_neg,clock_sum,clock_neg]
    abel
  change A V (tr (-clock t) (tr (clock s) f)) (T.U.move (-clock t) (T.U.move (clock s) v))
    (T.U.move (-clock t) (T.U.move (clock s) w)) = _
  rw [tr_tr,moved_sum,moved_sum,k]
  rfl

theorem smear_space (e : Smears A S) (x : E4) (a : Preserves A x) : Preserves S x := by
  intro V f v w
  rw [(e _ _ _ _).2,(e V f v w).2]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  change A V (tr (-clock t) (tr x f)) (T.U.move (-clock t) (T.U.move x v))
    (T.U.move (-clock t) (T.U.move x w)) = _
  rw [tr_tr,moved_sum,moved_sum,add_comm (-clock t) x,← tr_tr,← moved_sum,← moved_sum,a]
  rfl

theorem preserves_add {x y : E4} (a : Preserves S x) (b : Preserves S y) :
    Preserves S (x+y) := by
  intro V f v w
  change S V (tr (x+y) f) _ _ = _
  rw [← tr_tr,← moved_sum,← moved_sum,a,b]

theorem smear_move (e : Smears A S) (a : ∀ x : E4, x 0 = 0 → Preserves A x) (x : E4) :
    Preserves S x := by
  let z := x - clock (x 0)
  have k : z 0 = 0 := by simp [z,clock_component]
  have p := preserves_add (smear_space e z (a z k)) (smear_time e (x 0))
  rwa [show z + clock (x 0) = x by exact sub_add_cancel _ _] at p

#print axioms FieldReconstruction.smear_star
#print axioms FieldReconstruction.smear_time
#print axioms FieldReconstruction.smear_space
#print axioms FieldReconstruction.preserves_add
#print axioms FieldReconstruction.smear_move
end FieldReconstruction
