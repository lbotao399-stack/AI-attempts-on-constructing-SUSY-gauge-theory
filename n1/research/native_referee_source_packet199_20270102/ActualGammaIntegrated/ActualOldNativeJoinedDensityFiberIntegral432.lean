import ActualOldNativeJoinedDensityFiberProduct432
import ActualOldNativeComponentUncurryMeasure432
namespace Step17Source.Occupied.Marked
open XuGap XuGap.MagneticGrid Matrix MeasureTheory
open Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 500000
variable {I C:Type}[Fintype I][DecidableEq I][Fintype C][DecidableEq C]
theorem actualOldNativeJoinedDensityFiberIntegral432
    (p:I→C)(Cov:Matrix I I ℝ)(hCov:Cov.PosDef)
    (hcross:∀i j,p i≠p j→Cov i j=0)
    (y:ℝ)(hy:0<y)(β:ℂ)(hβ:0<β.re)
    (f:∀c:C,({i:I // p i=c}→ℝ)→ℂ):
    (∫z:I→ℝ,originalJoinedDensity944 (y⁻¹•Cov⁻¹) β z*
      ∏c:C,f c (fun i=>z i.1))=
    ∏c:C,∫z:{i:I // p i=c}→ℝ,
      originalJoinedDensity944 (y⁻¹•((Cov.toSquareBlock p c)⁻¹)) β z*f c z:=by
  classical
  let e:=Equiv.sigmaFiberEquiv p
  let localF:=fun c (z:{i:I // p i=c}→ℝ)=>
    originalJoinedDensity944 (y⁻¹•((Cov.toSquareBlock p c)⁻¹)) β z*f c z
  have he:∀z:I→ℝ,originalJoinedDensity944 (y⁻¹•Cov⁻¹) β z*
      (∏c:C,f c (fun i=>z i.1))=
      ∏c:C,localF c (fun i=>z i.1):=by
    intro z
    rw [actualOldNativeJoinedDensityFiberProduct432 p Cov hCov hcross y hy β hβ z,←Finset.prod_mul_distrib]
  simp_rw [he]
  have hp:=volume_measurePreserving_piCongrLeft (fun _ : I=>ℝ) e
  rw [←hp.integral_comp']
  have hE (x:(Σc:C,{i:I // p i=c})→ℝ) : (Equiv.piCongrLeft (fun _ : I=>ℝ) e) x = x∘e.symm := by
    funext j
    rw [Equiv.piCongrLeft_apply_eq_cast]
    simp [Function.comp_def]
  have hInv (c:C)(i:{i:I // p i=c}) : e.symm i.val = ⟨c,i⟩ := e.injective (by rw [e.apply_symm_apply]; rfl)
  simp_rw [MeasurableEquiv.coe_piCongrLeft,hE,Function.comp_apply,hInv]
  exact actualComponentReferenceIntegral (fun _ _=>ℝ) (fun _ _=>volume) localF
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeJoinedDensityFiberIntegral432
