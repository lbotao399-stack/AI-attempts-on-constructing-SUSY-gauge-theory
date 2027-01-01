import ActualPhysicalFourierBoxCore432
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! The actual ell entry descends continuously from its original
closed physical momentum cube to the unit additive 4-torus.
Only the true local ±π seam is used, not global principal split
periodicity or an arbitrary continuous torus function. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Set Function
open scoped BigOperators

abbrev ActualPhysicalClosedMomentum432:Type:={p:Momentum//p∈physicalMomentumBox}

def actualPhysicalTorusProject432 (p:ActualPhysicalClosedMomentum432):
    UnitAddTorus (Fin 4):=
  fun i=>((p.val i/(2*Real.pi):ℝ):UnitAddCircle)

theorem actualPhysicalTorusProjectSurjective432:
    Surjective actualPhysicalTorusProject432:=by
  intro x
  have h:∀i:Fin 4,∃u:ℝ,u∈Icc (-1/2:ℝ) (1/2) ∧ (u:UnitAddCircle)=x i:=by
    intro i
    have hi:x i∈(QuotientAddGroup.mk '' Icc (-1/2:ℝ) ((-1/2:ℝ)+1):Set UnitAddCircle):=by
      rw [AddCircle.coe_image_Icc_eq]
      exact mem_univ _
    obtain ⟨u,hu,he⟩:=hi
    refine ⟨u,?_,he⟩
    convert hu using 1 <;> norm_num
  choose u hu he using h
  have hp:(fun i:Fin 4=>2*Real.pi*u i)∈physicalMomentumBox:=by
    intro i
    constructor <;> nlinarith [(hu i).1,(hu i).2,Real.pi_pos,
      mul_nonneg (sub_nonneg.mpr (hu i).1) Real.pi_pos.le,
      mul_nonneg (sub_nonneg.mpr (hu i).2) Real.pi_pos.le]
  refine ⟨⟨_,hp⟩,?_⟩
  funext i
  unfold actualPhysicalTorusProject432
  have hpi:(2*Real.pi:ℝ)≠0:=by positivity
  rw [show 2*Real.pi*u i/(2*Real.pi)=u i by field_simp [hpi]]
  exact he i

theorem actualPhysicalTorusProjectContinuous432:
    Continuous actualPhysicalTorusProject432:=by
  apply continuous_pi
  intro i
  have h:Continuous (fun p:ActualPhysicalClosedMomentum432=>p.val i/(2*Real.pi)):=by
    have hc:Continuous (fun p:ActualPhysicalClosedMomentum432=>p.val i):=
      (continuous_apply i).comp continuous_subtype_val
    exact hc.div_const (2*Real.pi)
  exact (AddCircle.continuous_mk' (1:ℝ)).comp h

theorem actualPhysicalBoxCompact432:IsCompact physicalMomentumBox:=by
  rw [actualOrdinaryEllBoxEq432]
  exact isCompact_Icc

/-- Two true closed-box representatives can differ coordinatewise
only by zero or a single reciprocal ±2π seam. -/
theorem actualPhysicalTorusFiberCoord432 (p q:ActualPhysicalClosedMomentum432)
    (h:actualPhysicalTorusProject432 p=actualPhysicalTorusProject432 q)(i:Fin 4):
    q.val i=p.val i ∨ q.val i=p.val i+2*Real.pi ∨ p.val i=q.val i+2*Real.pi:=by
  have hi:=congrFun h i
  change ((p.val i/(2*Real.pi):ℝ):UnitAddCircle)=
    ((q.val i/(2*Real.pi):ℝ):UnitAddCircle) at hi
  have hz:((q.val i/(2*Real.pi)-p.val i/(2*Real.pi):ℝ):UnitAddCircle)=0:=by
    rw [AddCircle.coe_sub,hi,sub_self]
  obtain ⟨n,hn⟩:∃n:ℤ,n • (1:ℝ)=q.val i/(2*Real.pi)-p.val i/(2*Real.pi):=
    (AddCircle.coe_eq_zero_iff (1:ℝ)).mp hz
  have hpi:0<2*Real.pi:=by positivity
  have hr:(n:ℝ)*(2*Real.pi)=q.val i-p.val i:=by
    rw [zsmul_eq_mul,mul_one] at hn
    field_simp [hpi.ne'] at hn
    linarith
  have hnL:(-1:ℝ)≤(n:ℝ):=by
    apply (le_of_mul_le_mul_right _ hpi)
    linarith [(q.property i).1,(p.property i).2]
  have hnU:(n:ℝ)≤1:=by
    apply (le_of_mul_le_mul_right _ hpi)
    linarith [(q.property i).2,(p.property i).1]
  have hnl:(-1:ℤ)≤n:=by exact_mod_cast hnL
  have hnu:n≤1:=by exact_mod_cast hnU
  have hcases:n=0∨n=1∨n=-1:=by omega
  rcases hcases with rfl|rfl|rfl
  · left; norm_num at hr; linarith
  · right; left; norm_num at hr; linarith
  · right; right; norm_num at hr; linarith


def actualPhysicalTorusRepresentative432 (x:UnitAddTorus (Fin 4)):
    ActualPhysicalClosedMomentum432:=
  Function.surjInv actualPhysicalTorusProjectSurjective432 x

theorem actualPhysicalTorusRepresentativeProject432 (x:UnitAddTorus (Fin 4)):
    actualPhysicalTorusProject432 (actualPhysicalTorusRepresentative432 x)=x:=
  Function.rightInverse_surjInv actualPhysicalTorusProjectSurjective432 x


end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPhysicalTorusFiberCoord432
