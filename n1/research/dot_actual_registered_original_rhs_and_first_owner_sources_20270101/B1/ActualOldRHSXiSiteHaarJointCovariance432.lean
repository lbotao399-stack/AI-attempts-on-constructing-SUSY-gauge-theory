import ActualOldRHSXiLiftPhysicalReadCovariance432
import SeaRoots.Measure
import Mathlib.MeasureTheory.Measure.Pi

/-! Original RHS ξ and independent original probability
Haar site frames. Site relabel, fixed charge conjugation
by J and simultaneous physical gauge compensation all
preserve that SAME product law. No physical link-density
ratio and no separate per-region sampling. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.SeaRoots MeasureTheory
noncomputable section
variable {I:Type}[Fintype I]

def actualOldXiSiteFrameMeasure432:Measure (I→SU2):=
  Measure.pi (fun _=>gaugeHaar)

def actualOldXiSiteFrameAction432 (p:Equiv.Perm I)(j:SU2)(r:I→SU2)(g:I→SU2):I→SU2:=
  fun x=>j*g (p x)*j⁻¹*(r x)⁻¹

theorem actualOldXiSiteFramePermLaw432(p:Equiv.Perm I):
    MeasurePreserving (fun g:I→SU2=>fun x=>g(p x))
      (actualOldXiSiteFrameMeasure432 (I:=I)) actualOldXiSiteFrameMeasure432:=by
  let q:=MeasurableEquiv.arrowCongr' p.symm (MeasurableEquiv.refl SU2)
  exact measurePreserving_arrowCongr' (fun _=>gaugeHaar) (fun _=>gaugeHaar)
    p.symm (MeasurableEquiv.refl SU2) (fun _=>MeasurePreserving.id _)

theorem actualOldXiSiteFrameActionLaw432(p:Equiv.Perm I)(j:SU2)(r:I→SU2):
    MeasurePreserving (actualOldXiSiteFrameAction432 p j r)
      (actualOldXiSiteFrameMeasure432 (I:=I)) actualOldXiSiteFrameMeasure432:=by
  have h:MeasurePreserving (fun g:I→SU2=>fun x=>j*g x*(j⁻¹*(r x)⁻¹))
      (actualOldXiSiteFrameMeasure432 (I:=I)) actualOldXiSiteFrameMeasure432:=by
    exact measurePreserving_pi (fun _=>gaugeHaar) (fun _=>gaugeHaar)
      (f:=fun x u=>j*u*(j⁻¹*(r x)⁻¹)) (fun x=>two_sided _ _)
  simpa [Function.comp_def,actualOldXiSiteFrameAction432,mul_assoc] using
    h.comp (actualOldXiSiteFramePermLaw432 p)

def actualOldXiSiteFrameActionEquiv432(p:Equiv.Perm I)(j:SU2)(r:I→SU2):
    (I→SU2)≃ᵐ(I→SU2) where
  toFun:=actualOldXiSiteFrameAction432 p j r
  invFun g:=fun y=>j⁻¹*g(p.symm y)*r(p.symm y)*j
  left_inv g:=by
    funext y
    simp [actualOldXiSiteFrameAction432,mul_assoc]
  right_inv g:=by
    funext x
    simp [actualOldXiSiteFrameAction432,mul_assoc]
  measurable_toFun:=(actualOldXiSiteFrameActionLaw432 p j r).measurable
  measurable_invFun:=by
    apply measurable_pi_iff.mpr
    intro y
    exact (((measurable_const.mul (measurable_pi_apply (p.symm y))).mul measurable_const).mul measurable_const)

theorem actualOldXiSiteFrameActionIntegral432 (p:Equiv.Perm I)(j:SU2)(r:I→SU2)
    (f:(I→SU2)→ℂ):
    (∫g,f (actualOldXiSiteFrameAction432 p j r g) ∂actualOldXiSiteFrameMeasure432)=
      ∫g,f g ∂actualOldXiSiteFrameMeasure432:=
  (actualOldXiSiteFrameActionLaw432 p j r).integral_comp
    (actualOldXiSiteFrameActionEquiv432 p j r).measurableEmbedding f

/-- Actual simultaneous raw local gauge/charge action: after
compensating the original sampled site frames the pre-repair
conjugated link becomes just the fixed charge transform of
its old value. Signed direction reverse uses same group
identity on inverse link with swapped endpoints. -/
theorem actualOldXiFrameCompensation432 (j rx ry gx gy U:SU2):
    (j*gx*j⁻¹*rx⁻¹)*(rx*(j*U*j⁻¹)*ry⁻¹)*(j*gy*j⁻¹*ry⁻¹)⁻¹=
      j*(gx*U*gy⁻¹)*j⁻¹:=by
  group

/-- Exact finite instruction and Haar fiber joint reindex;
for each true transformed ξ the same whole observer is
evaluated with its transformed site frame array. -/
variable {n:ℕ}[NeZero n]
open XuGap.ActualRepairInstructionOrbit851 ActualNativeFaceSelectorBall851
variable {G:Type}[Group G][Fintype G]
variable (p:Equiv.Perm (Fin 4))(e:Fin 4→Bool)(t:Index)(R:ℕ)(g:G)
variable (pSite:Equiv.Perm I)(j:SU2)(r:I→SU2)
local notation "A"=>DisplacementFields (n:=n) R×ScaledMarks n G
theorem actualOldXiInstructionSiteHaarJoint432 (f:A→(I→SU2)→ℂ):
    (∑a:A,(instructionLaw R a:ℂ)*
      (∫u,f (actualOldXiInstructionLiftEquiv432 p e t R g a)
        (actualOldXiSiteFrameAction432 pSite j r u) ∂actualOldXiSiteFrameMeasure432))=
      ∑a:A,(instructionLaw R a:ℂ)*(∫u,f a u ∂actualOldXiSiteFrameMeasure432):=by
  simp_rw [actualOldXiSiteFrameActionIntegral432]
  exact actualOldXiInstructionLiftIntegral432 p e t R g
    (fun a=>∫u,f a u ∂actualOldXiSiteFrameMeasure432)

end
end Step17Source.Occupied.Marked
