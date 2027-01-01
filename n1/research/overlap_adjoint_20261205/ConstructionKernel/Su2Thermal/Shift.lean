import Su2Thermal.Contacts

/-! The reflected positive link is read at its stored origin. Reflection
and every integer time translation leave the spatial radius unchanged. -/

open Thermal
set_option maxHeartbeats 1400000
set_option maxRecDepth 4400

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/BoxShift.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}
open Torus
variable {n : Shape} {k : ℕ}
variable {d b : ℕ} {l : Shape} {x y : CoverSite}
variable {a c : BoxScalar} {u v : BoxVector} {X Y : BoxTest}

theorem box_translate (n : Shape) (i : CoverSlot) (y : CoverSite) :
    (translate y).row (boxRow n i) = boxRow n (i.1+y,i.2) := by
  have he : (translate (n:=n) y).slot (projectSlot n i) = projectSlot n (i.1+y,i.2) :=
    Prod.ext (project_translate i.1 y) rfl
  funext j
  obtain ⟨j,rfl⟩ := (translate (n:=n) y).slot.surjective j
  rw [Move.row_at,boxRow,boxRow,← he]
  simp only [Pi.single_apply,Equiv.apply_eq_iff_eq]
  split
  · rename_i hj
    rw [hj,sign_translate]
    rfl
  · rw [zero_mul]

theorem agreesIn.translate_cfg {U : Config n} {V : Config l} (ha : agreesIn (d+b) U V)
    (hy : inCube b y) :
    agreesIn d ((translate y).cfg U) ((translate y).cfg V) := by
  refine ⟨ha.1,?_⟩
  intro x hx j
  simp only [Move.cfg,project_translate]
  exact ha.2 _ (hx.add hy) j

theorem cylinder.translate (h : cylinder d a) (hy : inCube b y) :
    cylinder (d+b) (fun r U => a r ((Torus.translate y).cfg U)) := by
  intro r s hr hs U V ha
  exact h r s (by omega) (by omega) _ _ (ha.translate_cfg hy)

theorem boxVector.translate (h : boxVector d u) (hy : inCube b y) :
    boxVector (d+b) (fun r U => (Torus.translate y).row (u r ((Torus.translate y).cfg U))) := by
  induction h with
  | basis i hi =>
    simp only [box_translate]
    exact boxVector.basis (i.1+y,i.2) (hi.add hy)
  | zero => simpa only [Pi.zero_apply,map_zero] using boxVector.zero (d:=d+b)
  | add _ _ hf hg =>
    simp only [Pi.add_apply,map_add]
    exact hf.add hg
  | smul hc _ hv =>
    simp only [map_smul]
    exact boxVector.smul (hc.translate hy) hv

theorem boxTest.translate (h : boxTest d X) (hy : inCube b y) :
    boxTest (d+b) (fun r => moveSource r (Torus.translate y) (X r)) := by
  induction h with
  | zero =>
    convert boxTest.zero (d:=d+b) using 1
    funext r U
    simp [moveSource]
  | add _ _ hf hg =>
    convert hf.add hg using 1
    funext r U
    simp only [moveSource,Pi.add_apply,map_add]
  | word c f hc hf =>
    simp only [source_move_word]
    exact boxTest.word _ _ (hc.translate hy) (fun j => (hf j).translate hy)

theorem time_inCube (s : ℤ) : inCube 0 (timeVector s) := by
  intro j hj
  simp [timeVector,hj]

theorem boxTest.time (h : boxTest d X) (s : ℤ) :
    boxTest d (fun r => timeShift r s (X r)) :=
  h.translate (time_inCube s)

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/BoxHop.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}
open Torus
variable {n : Shape} {k : ℕ}
variable {d b : ℕ} {l : Shape} {x y : CoverSite}

def coverStep (j : Fin 4) : CoverSite := fun i => if i = j then 1 else 0

theorem step_inCube (j : Fin 4) : inCube 1 (coverStep j) := by
  intro i _
  unfold coverStep
  split <;> norm_num

theorem timeStep_inCube : inCube 0 (coverStep 3) := by
  intro i hi
  simp [coverStep,hi]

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

theorem sign_step (n : Shape) (x : CoverSite) (j : Fin 4) :
    liftSign n (x + coverStep j) = liftSign n x * spinSeam (projectSite n x) j := by
  rw [sign_translate,translate_sgn,Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
  · simp only [coverStep,ite_true,turn_step]
    rfl
  · intro i _ hi
    simp [coverStep,hi,turn_zero]

theorem sign_back (n : Shape) (x : CoverSite) (j : Fin 4) :
    liftSign n (x - coverStep j) =
      liftSign n x * spinSeam (projectSite n (x - coverStep j)) j := by
  have he := sign_step n (x-coverStep j) j
  rw [sub_add_cancel] at he
  rw [he,mul_assoc]
  unfold spinSeam
  split <;> simp

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/BoxMirror.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}
open Torus
variable {n : Shape} {k : ℕ}
variable {d b : ℕ} {l : Shape} {x y : CoverSite}

def reverseTime (x : CoverSite) : CoverSite := fun j => if j = 3 then -x j else x j

theorem inCube.reverse (h : inCube d x) : inCube d (reverseTime x) := by
  intro j hj
  simpa only [reverseTime,if_neg hj] using h j hj

theorem project_reverse (n : Shape) (x : CoverSite) :
    projectSite n (reverseTime x) = rsite 3 (projectSite n x) := by
  apply site_ext
  intro j
  rw [project_coord,coord_rsite,project_coord]
  unfold reverseTime
  split
  · exact cls_neg _
  · rfl

theorem sign_reverse (n : Shape) (x : CoverSite) :
    liftSign n (reverseTime x) = liftSign n x * (-rsgn 3 (projectSite n x)) := by
  have hh := turn_mirror (x 3) (0 : Fin (axis n 3))
  simp only [zero_add,Fin.val_zero,ite_true,neg_zero,neg_one_mul] at hh
  have he : turnSign (axis n 3) (reverseTime x 3) 0 =
      turnSign (axis n 3) (x 3) 0 * (-rsgn 3 (projectSite n x)) := by
    simp only [reverseTime,ite_true,rsgn,project_coord,mul_neg,hh,neg_neg]
  simp only [liftSign]
  rw [← Finset.mul_prod_erase _ (fun j => turnSign (axis n j) (reverseTime x j) 0) (Finset.mem_univ 3),
    ← Finset.mul_prod_erase _ (fun j => turnSign (axis n j) (x j) 0) (Finset.mem_univ 3),he,mul_right_comm]
  congr 1

theorem box_mirror (n : Shape) (i : CoverSlot) :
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

theorem box_reflected (n : Shape) (i : CoverSlot) :
    reflectedRow n (boxRow n i) =
      (if i.2.1 = 0 ∨ i.2.1 = 3 then (-1:ℂ) else 1) •
        boxRow n (reverseTime i.1 + coverStep 3,i.2.1.rev,i.2.2) := by
  rw [reflectedRow,LinearMap.comp_apply,box_mirror,map_smul]
  exact congrArg (_ • ·) (box_translate n _ (coverStep 3))

theorem agreesIn.reflection {U : Config n} {V : Config l} (h : agreesIn d U V) :
    agreesIn d (reflectedLinks U) (reflectedLinks V) := by
  refine ⟨h.1,?_⟩
  intro x hx j
  rw [reflected_links_read,reflected_links_read,← project_reverse,← project_reverse,
    ← project_advance,← project_advance]
  split
  · rw [h.2 _ hx.reverse 3]
  · exact h.2 _ (hx.reverse.add timeStep_inCube) j

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/BoxReflect.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}
open Torus
variable {n : Shape} {k : ℕ}
variable {d b : ℕ} {l : Shape} {x y : CoverSite}
variable {a c : BoxScalar} {u v : BoxVector} {X Y : BoxTest}

theorem cylinder.reflected (h : cylinder d c) :
    cylinder d (fun r U => star (c r (reflectedLinks U))) := by
  intro r s hr hs U V e
  exact h.conj r s (by omega) (by omega) _ _ e.reflection

theorem boxVector.reflection (h : boxVector d u) :
    boxVector d (fun r U => reflectedRow r.geometry.n (u r (reflectedLinks U))) := by
  induction h with
  | basis i hi =>
    simp only [box_reflected]
    exact (boxVector.basis (reverseTime i.1 + coverStep 3,i.2.1.rev,i.2.2)
      (hi.reverse.add timeStep_inCube)).const_smul _
  | zero => simpa only [Pi.zero_apply,map_zero] using boxVector.zero (d:=d)
  | add _ _ hf hg =>
    simp only [Pi.add_apply,map_add]
    exact hf.add hg
  | smul hc _ hv =>
    simp only [map_smulₛₗ,starRingEnd_apply]
    exact boxVector.smul hc.reflected hv

theorem boxTest.reflection (h : boxTest d X) :
    boxTest d (fun r => reflected r (X r)) := by
  induction h with
  | zero =>
    convert boxTest.zero (d:=d) using 1
    funext r
    simpa using reflected_smul r 0 (1 : SourcePolynomial r)
  | add _ _ hf hg =>
    simp only [Pi.add_apply,reflected_add]
    exact hf.add hg
  | word c f hc hf =>
    simp only [source_reflected_word]
    exact boxTest.word _ _ hc.reflected (fun i => (hf i.rev).reflection)

theorem boxTest.unit : boxTest d 1 := by
  convert boxTest.word (fun _ _ => 1) (fun _ : Fin 0 => 0) (cylinder.constant 1)
    (fun _ => boxVector.zero) using 1
  funext r U
  simp only [insertion,blade_nil,one_smul,Pi.one_apply]

theorem boxTest.times (F : Fin k → BoxTest) (t : Fin k → ℤ)
    (hf : ∀ i, boxTest d (F i)) :
    boxTest d (fun r => timeWord r (fun j => F j r) t) := by
  induction k with
  | zero => simp only [timeWord,List.ofFn_zero,List.prod_nil]; exact boxTest.unit
  | succ k ih =>
    have h := (hf 0).time (t 0)
    have g := ih (fun j => F j.succ) (fun j => t j.succ) (fun j => hf j.succ)
    simp only [timeWord,List.ofFn_succ,List.prod_cons]
    exact h.mul g

theorem boxTest.reflected_product (h : boxTest d X) (g : boxTest d Y) :
    boxTest d (fun r => composeChart r (reflected r (X r)) (Y r)) :=
  h.reflection.compose g

end Thermal.Su2Construction
end
end
