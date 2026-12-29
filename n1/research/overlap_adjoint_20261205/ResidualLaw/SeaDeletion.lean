import ResidualLaw.SeaSkew
import XuGap.ContactRecursion
import XuGap.EquationDeletions

/-! Left-source order on the original massive Pfaffian. A true mark
retains the raw unit contact. The remaining rows keep their order
and repeated occurrences have distinct positions. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
namespace XuGap
open OriginalMeasure OriginalMeasure.Occupied
open ActualFiniteSU2OverlapU01 ActualU2VacuumSign ActualU2PfaffianBinomial ActualU2GWAlgebra
set_option maxHeartbeats 2900000
set_option maxRecDepth 4900
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)
variable (h : gaugeDensity β U ≠ 0) {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)
open scoped ComplexConjugate

def sea_field (t : ℝ) (mark : Bool) : Ket (Slot n) :=
  if mark then fieldKet U t else times (contact n) (fieldKet U t)

def sea_source (t : ℝ) (mark : Bool) : Ket (Slot n) :=
  (sea_field U t mark).comp tilt

def sea_kernel (t : ℝ) (mark : Bool) : Op n :=
  if mark then sea_raw U t else ((1-t:ℝ):ℂ) • sea_covariance U t

theorem sea_source_empty (t : ℝ) (mark : Bool) : sea_source U t mark 1 = vacuum U t := by
  cases mark <;> simp only [sea_source,sea_field,Bool.false_eq_true,if_false,if_true,
    times,LinearMap.comp_apply,tilt_empty,contact_shear.empty,field_empty]

theorem sea_source_word (t : ℝ) (k : ℕ) (f : Fin k → Test (Slot n)) :
    sea_source U t true (letters (List.ofFn f)) = (-Complex.I)^k * fieldWord U t k f := by
  rw [letters_blade,sea_source,LinearMap.comp_apply,tilt_blade,map_smul,
    sea_field,if_pos rfl,field_read,smul_eq_mul]

theorem sea_recover (t : ℝ) :
    times (contact n) (sea_source U t false) = sea_source U t true := by
  apply LinearMap.ext
  intro a
  change fieldKet U t (sourceAction (contact n) (tilt (sourceAction (contact n) a))) =
    fieldKet U t (tilt a)
  rw [tilt_contact,twisted,LinearMap.comp_apply,← Module.End.mul_apply (sourceAction (auxiliary n)) (sourceAction (contact n)),
    ← map_mul,auxiliary_cancel,map_one,Module.End.one_apply]

theorem sea_contact_recursion (t : ℝ) (u : Test (Slot n)) (l : List (Test (Slot n))) :
    sea_source U t true (letters (u::l)) =
      times (contact n) ((sea_source U t false).comp (LinearMap.mulLeft ℂ (gen u))) (letters l) +
      ∑ i : Fin l.length, (-1:ℂ)^i.val *
        ((u ᵥ* (-charge)) ⬝ᵥ l.get i) * sea_source U t true (letters (l.eraseIdx i.val)) := by
  have e := contact_shear.unfold u l (sea_source U t false)
  rw [sea_recover] at e
  simpa only [Matrix.vecMul_neg,neg_dotProduct,mul_neg,neg_mul,Finset.sum_neg_distrib,
    sub_eq_add_neg] using e

include h hm hm1 in
theorem sea_field_deletes (mark : Bool) (x : Test (Slot n)) :
    Deletes (sea_field U m mark) x (-(x ᵥ* sea_kernel U m mark)) := by
  intro a
  rw [map_neg (remove (I := Slot n)),LinearMap.neg_apply,map_neg,neg_neg]
  cases mark
  · change fieldKet U m (sourceAction (contact n) (raw x a)) =
      fieldKet U m (sourceAction (contact n)
        (remove (x ᵥ* (((1-m:ℝ):ℂ) • sea_covariance U m)) a))
    rw [contact_move,sea_center_read β U h hm hm1,contact_shear.contract,
      row_scale_right,map_smul,LinearMap.smul_apply,map_smul,smul_eq_mul]
  · exact sea_raw_read β U h hm hm1 x a

include h hm hm1 in
theorem sea_source_deletes (mark : Bool) (x : Test (Slot n)) :
    Deletes (sea_source U m mark) x (x ᵥ* sea_kernel U m mark) := by
  have e := (sea_field_deletes β U h hm hm1 mark x).tilted
  rwa [neg_neg] at e

include h hm hm1 in
theorem sea_source_ordered (mark : Bool) (x : Test (Slot n)) (l : List (Test (Slot n))) :
    sea_source U m mark (letters (x::l)) =
      ∑ i : Fin l.length, (-1:ℂ)^i.val *
        ((x ᵥ* sea_kernel U m mark) ⬝ᵥ l.get i) *
        sea_source U m mark (letters (l.eraseIdx i.val)) :=
  (sea_source_deletes β U h hm hm1 mark x).ordered l

#print axioms XuGap.sea_field
#print axioms XuGap.sea_source
#print axioms XuGap.sea_kernel
#print axioms XuGap.sea_source_empty
#print axioms XuGap.sea_source_word
#print axioms XuGap.sea_recover
#print axioms XuGap.sea_contact_recursion
#print axioms XuGap.sea_field_deletes
#print axioms XuGap.sea_source_deletes
#print axioms XuGap.sea_source_ordered
end XuGap
