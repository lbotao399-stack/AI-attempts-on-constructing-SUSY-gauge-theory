import ActualOldNativeGaussianFiberDensity432
namespace Step17Source.Occupied.Marked
open XuGap XuGap.MagneticGrid Matrix MeasureTheory
open Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 500000
variable {I C:Type}[Fintype I][DecidableEq I][Fintype C][DecidableEq C]
theorem actualOldNativeJoinedDensityFiberProduct432
    (p:I→C)(Cov:Matrix I I ℝ)(hCov:Cov.PosDef)
    (hcross:∀i j,p i≠p j→Cov i j=0)
    (y:ℝ)(hy:0<y)(β:ℂ)(hβ:0<β.re)(z:I→ℝ):
    originalJoinedDensity944 (y⁻¹•Cov⁻¹) β z=
      ∏c:C,originalJoinedDensity944 (y⁻¹•((Cov.toSquareBlock p c)⁻¹)) β
        (fun i:{i:I // p i=c}=>z i.1):=by
  classical
  have hscaled:(y•Cov).PosDef:=hCov.smul hy
  have hz:∀i j,p i≠p j→(y•Cov) i j=0:=by
    intro i j hij
    simp [hcross i j hij]
  have h:=actualComplexDensityFiberProduct p (y•Cov) hscaled hz β hβ z
  have eInv:(y•Cov)⁻¹=y⁻¹•Cov⁻¹:=
    Matrix.inv_smul' Cov (Units.mk0 y hy.ne') hCov.det_pos.ne'.isUnit
  have eBlock:∀c:C,((y•Cov).toSquareBlock p c)⁻¹=
      y⁻¹•((Cov.toSquareBlock p c)⁻¹):=by
    intro c
    have hB:(Cov.toSquareBlock p c).PosDef:=
      originalSelectedCovariancePD944 Cov hCov ⟨Subtype.val,Subtype.val_injective⟩
    change (y•Cov.toSquareBlock p c)⁻¹=_
    exact Matrix.inv_smul' _ (Units.mk0 y hy.ne') hB.det_pos.ne'.isUnit
  rw [eInv] at h
  simp_rw [eBlock] at h
  exact h
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeJoinedDensityFiberProduct432
