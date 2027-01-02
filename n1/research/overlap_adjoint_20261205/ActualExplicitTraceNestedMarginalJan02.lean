import B7ActualOldComponentExplicitUsedMarginal432
import Mathlib.MeasureTheory.Integral.Prod

/-! Exact nested selected marginal on the original full covariance
and actual physical complex normalization. This returns a complete
single-trace observer from a larger class Used chart, not a new
normalization or a cut of a precision inverse. Source-only pending
original dependency closure. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open Matrix MeasureTheory
noncomputable section
variable {n:ℕ}[NeZero n]
variable {I R:Type}[Fintype I][DecidableEq I][Fintype R]
variable (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)
variable (U:Finset I)(V:Finset U)(y:ℝ)(hy:0<y)(β:ℂ)(hβ:0<β.re)
variable (hCov:(w.cov A).PosDef)

theorem actualExplicitTraceNestedDensityJan02(z:V→ℝ):
    (∫ u:{i:U//i∉V}→ℝ,
      actualComplexDensity (actualHeldLocalPrecision w A U y) β
        (Sum.elim z u∘(actualUsedUnusedEquiv V).symm))=
      actualComplexDensity (actualHeldLocalPrecision (actualUsedCoordinateWindow w U) A V y) β z:=by
  have hp:=actualHeldLocalPrecision_supply w A U y hy hCov
  have h0:actualOldComponentCoordinates432 (actualUsedCoordinateWindow w U)
      (∅:Finset (Link n)) V=V:=by
    classical
    ext i
    simp [actualOldComponentCoordinates432,actualOldUsedCoordinates_mem432]
  have h:=actualOldComponentGaussianDensity432 (actualUsedCoordinateWindow w U) A
    (∅:Finset (Link n)) V y hy β hβ hp.1
  rw [h0] at h
  exact h z

/-- Explicit product-to-original-coordinate equivalence; its
Lebesgue volume property is the standard finite-index
reindexing, not an absolute-density comparison. -/
def actualExplicitTraceNestedProductEquivJan02:
    ((V→ℝ)×({i:U//i∉V}→ℝ))≃ᵐ(U→ℝ):=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : V⊕{i:U//i∉V}=>ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : U=>ℝ) (actualUsedUnusedEquiv V))

theorem actualExplicitTraceNestedProductVolumeJan02:
    MeasurePreserving (actualExplicitTraceNestedProductEquivJan02 U V) volume volume:=by
  exact (volume_measurePreserving_sumPiEquivProdPi_symm
    (fun _ : V⊕{i:U//i∉V}=>ℝ)).trans
    (volume_measurePreserving_piCongrLeft (fun _ : U=>ℝ) (actualUsedUnusedEquiv V))

theorem actualExplicitTraceNestedProductValueJan02(z:V→ℝ)(u:{i:U//i∉V}→ℝ):
    actualExplicitTraceNestedProductEquivJan02 U V (z,u)=
      Sum.elim z u∘(actualUsedUnusedEquiv V).symm:=by
  funext i
  unfold actualExplicitTraceNestedProductEquivJan02
  simp [MeasurableEquiv.coe_piCongrLeft,Function.comp_def]
  cases h:(actualUsedUnusedEquiv V).symm i <;> rfl

/-- For one actual integrable coefficient that depends only on
its complete retained trace, the larger class marginal returns
the smaller principal covariance. No additional normalization.
The supplied integrability is of the original selected coefficient
times the original normalized complex density. -/
theorem actualExplicitTraceNestedIntegralJan02
    (f:(V→ℝ)→ℂ)
    (hInt:Integrable (fun z:U→ℝ=>f (fun i:V=>z i.val)*
      actualComplexDensity (actualHeldLocalPrecision w A U y) β z)):
    (∫z:U→ℝ,f (fun i:V=>z i.val)*
      actualComplexDensity (actualHeldLocalPrecision w A U y) β z)=
    ∫z:V→ℝ,f z*actualComplexDensity
      (actualHeldLocalPrecision (actualUsedCoordinateWindow w U) A V y) β z:=by
  let g:=fun z:U→ℝ=>f (fun i:V=>z i.val)*
    actualComplexDensity (actualHeldLocalPrecision w A U y) β z
  let F:=fun z:(V→ℝ)×({i:U//i∉V}→ℝ)=>f z.1*
    actualComplexDensity (actualHeldLocalPrecision w A U y) β
      (Sum.elim z.1 z.2∘(actualUsedUnusedEquiv V).symm)
  let e:=actualExplicitTraceNestedProductEquivJan02 U V
  have hm:=actualExplicitTraceNestedProductVolumeJan02 U V
  have he:g∘e=F:=by
    funext p
    rcases p with ⟨z,u⟩
    unfold g F
    rw [actualExplicitTraceNestedProductValueJan02]
    congr 1
    funext i
    simp [actualUsedUnusedEquiv,Function.comp_def]
  have hF:Integrable F:=by
    rw [←he]
    exact hm.integrable_comp_of_integrable hInt
  calc
    _=∫p,g (e p):=(hm.integral_comp' g).symm
    _=∫p,F p:=by simp only [←he,Function.comp_apply]
    _=∫z:V→ℝ,∫u:{i:U//i∉V}→ℝ,F (z,u):=integral_prod F hF
    _=_:=by
      apply integral_congr_ae
      filter_upwards [] with z
      unfold F
      rw [integral_const_mul,actualExplicitTraceNestedDensityJan02 w A U V y hy β hβ hCov z]

end
end Step17Source.Occupied.Marked
