import Su2Construction.BoxShift

/-! One signed hop on the lifted lattice. Both directions use the
same stored link at its positive origin. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000

open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied

variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}

open Torus
variable {n k : ℕ} [NeZero n]

variable {d b l : ℕ} [NeZero l] {x y : CoverSite}


def coverStep (j : Fin 4) : CoverSite := fun i => if i = j then 1 else 0

theorem step_inCube (j : Fin 4) : inCube 1 (coverStep j) := by
  intro i
  unfold coverStep
  split <;> norm_num

theorem project_advance (x : CoverSite) (j : Fin 4) :
    projectSite n (x + coverStep j) = advance (projectSite n x) j := by
  apply site_ext
  intro i
  rw [project_coord,coord_advance,project_coord,Pi.add_apply,cls_add]
  by_cases he : i = j <;> simp [he,coverStep,cls_zero,cls_one]

theorem project_retreat (x : CoverSite) (j : Fin 4) :
    projectSite n (x - coverStep j) = retreat (projectSite n x) j := by
  have he := project_advance (n:=n) (x-coverStep j) j
  rw [sub_add_cancel] at he
  rw [he,Torus.retreat_advance]

theorem turn_step (c : Fin n) : turnSign n 1 c = axisSeam c := by
  have h := c.isLt
  by_cases hw : c.val + 1 = n
  · have he : wraps n 1 c = 1 := wraps_unique (r:=0) (by omega) le_rfl (by omega)
    simp [turnSign,axisSeam,he,hw]
  · have he : wraps n 1 c = 0 :=
      wraps_unique (r:=(c.val:ℤ)+1) (by ring) (by omega) (by omega)
    simp [turnSign,axisSeam,he,hw]

theorem sign_step (n : ℕ) [NeZero n] (x : CoverSite) (j : Fin 4) :
    liftSign n (x + coverStep j) = liftSign n x * spinSeam (projectSite n x) j := by
  rw [sign_translate,translate_sgn,Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
  · simp only [coverStep,ite_true,turn_step]
    rfl
  · intro i _ hi
    simp [coverStep,hi,turn_zero]

theorem sign_back (n : ℕ) [NeZero n] (x : CoverSite) (j : Fin 4) :
    liftSign n (x - coverStep j) =
      liftSign n x * spinSeam (projectSite n (x - coverStep j)) j := by
  have he := sign_step n (x-coverStep j) j
  rw [sub_add_cancel] at he
  rw [he,mul_assoc]
  unfold spinSeam
  split <;> simp

end XuGap.Su2Construction
end
