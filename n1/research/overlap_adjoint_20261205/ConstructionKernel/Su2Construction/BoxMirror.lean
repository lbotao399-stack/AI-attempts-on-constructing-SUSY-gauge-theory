import Su2Construction.BoxHop
import Su2Construction.TimeGroup

/-! The inverse-charge spin signs on the integer labels are independent
of the period. The sign at the antiperiodic seam is included exactly. -/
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


def reverseTime (x : CoverSite) : CoverSite := fun j => if j = 3 then -x j else x j

theorem inCube.reverse (h : inCube d x) : inCube d (reverseTime x) := by
  intro j
  unfold reverseTime
  split
  · rw [abs_neg]; exact h j
  · exact h j

theorem project_reverse (n : ℕ) [NeZero n] (x : CoverSite) :
    projectSite n (reverseTime x) = rsite 3 (projectSite n x) := by
  apply site_ext
  intro j
  rw [project_coord,coord_rsite,project_coord]
  unfold reverseTime
  split
  · exact cls_neg _
  · rfl

theorem sign_reverse (n : ℕ) [NeZero n] (x : CoverSite) :
    liftSign n (reverseTime x) = liftSign n x * (-rsgn 3 (projectSite n x)) := by
  have hh := turn_mirror (x 3) (0 : Fin n)
  simp only [zero_add,Fin.val_zero,ite_true,neg_zero,neg_one_mul] at hh
  have he : turnSign n (reverseTime x 3) 0 =
      turnSign n (x 3) 0 * (-rsgn 3 (projectSite n x)) := by
    simp only [reverseTime,ite_true,rsgn,project_coord,mul_neg,hh,neg_neg]
  simp only [liftSign]
  rw [← Finset.mul_prod_erase _ (fun j => turnSign n (reverseTime x j) 0) (Finset.mem_univ 3),
    ← Finset.mul_prod_erase _ (fun j => turnSign n (x j) 0) (Finset.mem_univ 3),he,mul_right_comm]
  congr 1

theorem box_mirror (n : ℕ) [NeZero n] (i : CoverSlot) :
    mirrorRow n (boxRow n i) =
      (if i.2.1 = 0 ∨ i.2.1 = 3 then (-1:ℂ) else 1) •
        boxRow n (reverseTime i.1,i.2.1.rev,i.2.2) := by
  have he : mirrorSlot (projectSlot n i) =
      projectSlot n (reverseTime i.1,i.2.1.rev,i.2.2) :=
    Prod.ext (project_reverse n i.1).symm rfl
  funext j
  obtain ⟨j,hj⟩ := (mirrorEquiv n).surjective j
  change mirrorSlot j = _ at hj
  subst_vars
  rw [mirror_at,boxRow,Pi.smul_apply,boxRow,← he]
  have hm : mirrorSlot j = mirrorSlot (projectSlot n i) ↔ j = projectSlot n i :=
    (mirrorEquiv n).apply_eq_iff_eq
  simp only [Pi.single_apply,hm]
  split
  · rename_i hj
    subst j
    simp only [projectSlot,sign_reverse,mirrorSign,sign_star,smul_eq_mul]
    ring
  · simp

theorem box_reflected (n : ℕ) [NeZero n] (i : CoverSlot) :
    reflectedRow n (boxRow n i) =
      (if i.2.1 = 0 ∨ i.2.1 = 3 then (-1:ℂ) else 1) •
        boxRow n (reverseTime i.1 + coverStep 3,i.2.1.rev,i.2.2) := by
  rw [reflectedRow,LinearMap.comp_apply,box_mirror,map_smul]
  exact congrArg (_ • ·) (box_translate n _ (coverStep 3))

theorem agreesIn.reflection {U : Config n} {V : Config l} (h : agreesIn (d+1) U V) :
    agreesIn d (reflectedLinks U) (reflectedLinks V) := by
  intro x hx j
  rw [reflected_links_read,reflected_links_read,← project_reverse,← project_reverse,
    ← project_advance,← project_advance]
  split
  · rw [h _ (hx.reverse.mono d.le_succ) 3]
  · exact h _ (hx.reverse.add (step_inCube 3)) j

end XuGap.Su2Construction
end
