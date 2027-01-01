import ActualOldNativeCurvatureJetDeltaRebound432
import ActualOldNativePathJetGaugeRebound432
import ActualOldNativePathJetFlatRebound432

namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeAdjointPathLipschitz851
  XuGap.ActualNativeAdditiveAxialCurl851
open scoped Matrix BigOperators Matrix.Norms.L2Operator
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualOldGaugeTangentNormLe432(g:Site n→SU2)(X:Link n→Mat2)(e:Link n):
    ‖actualOldJetGaugeTangent432 g X e‖≤‖X e‖:=by
  unfold actualOldJetGaugeTangent432
  calc
    _≤‖fundamental (g e.1)*X e‖*‖fundamental (g e.1)⁻¹‖:=norm_mul_le _ _
    _≤(‖fundamental (g e.1)‖*‖X e‖)*‖fundamental (g e.1)⁻¹‖:=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _=_:=by simp [fund_norm_one]

theorem actualOldCurvatureRouteClosed432(x:Site n)(μ ν:Fin 4):
    endSigned x (nativeSelectedFaceRoute μ ν)=x:=by
  change retreat (retreat (advance (advance x μ) ν) μ) ν=x
  rw [←XuGap.ActualNativeSignedPathStokes948.advance_retreat_comm (advance x μ) μ ν,retreat_advance,retreat_advance]

theorem actualOldNativeCurvatureGaugeFlatDelta432(U:Config n)(g:Site n→SU2)
    (x:Site n)(μ ν:Fin 4)(e:Link n)(c c':Fin 3)(ε:ℝ)(hε:0≤ε)
    (h:∀l∈routeStoredLinks x (nativeSelectedFaceRoute μ ν),
      ‖fundamental (actualOldJetGaugeField432 g U l)-1‖≤ε ∧
      ‖fundamental ((actualOldJetGaugeField432 g U l)⁻¹)-1‖≤ε):
    |actualNativeCurvatureJet U x μ ν e c c'-
      colorCoeff (fundamental (g x)⁻¹*
        actualOldMatrixAdditivePath432 (actualOldJetGaugeTangent432 g (oneStoredColor e c))
          x (nativeSelectedFaceRoute μ ν)*fundamental (g x)) c'|≤16*ε:=by
  let X:=oneStoredColor e c
  let Y:=actualOldJetGaugeTangent432 g X
  let p:=nativeSelectedFaceRoute μ ν
  have hY:∀l,‖Y l‖≤(1:ℝ):=by
    intro l
    exact (actualOldGaugeTangentNormLe432 g X l).trans (by
      by_cases he:l=e <;> simp [X,oneStoredColor,he,physicalColorBasisNorm])
  have hd:=actualOldLocalPathJetDeltaOne432 (actualOldJetGaugeField432 g U) (fun _=>1) Y x
    p 1 ε (by norm_num) hε hY (by
      intro l hl
      rw [actualOldJetReadEqPhysical432] at hl
      simpa [fund_one,p] using h l hl)
  rw [show Y=actualOldJetGaugeTangent432 g X from rfl,
    actualOldPathJetGaugeOne432,actualOldPathJetFlatOne432] at hd
  have hc:endSigned x p=x:=actualOldCurvatureRouteClosed432 x μ ν
  rw [hc] at hd
  let A:=pathJet U X x p 1
  let F:=actualOldMatrixAdditivePath432 Y x p
  let u:=fundamental (g x)
  let v:=fundamental (g x)⁻¹
  have huv:u*v=1:=actualOldFundInvProduct432 (g x)
  have hvu:v*u=1:=actualOldFundProductInv432 (g x)
  have he:A-v*F*u=v*(u*A*v-F)*u:=by
    rw [show v*(u*A*v-F)*u=(v*u)*A*(v*u)-v*F*u by noncomm_ring,hvu,mul_one,one_mul]
  have hn:‖A-v*F*u‖≤‖u*A*v-F‖:=by
    rw [he]
    calc
      _≤‖v*(u*A*v-F)‖*‖u‖:=norm_mul_le _ _
      _≤(‖v‖*‖u*A*v-F‖)*‖u‖:=mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _=_:=by simp [v,u,fund_norm_one]
  have hcol:=actualOldColorCoeffNorm432 (A-v*F*u) c'
  have hsub:colorCoeff (A-v*F*u) c'=colorCoeff A c'-colorCoeff (v*F*u) c':=by
    have hh:=colorCoeff_add (A-v*F*u) (v*F*u) c'
    rw [sub_add_cancel] at hh
    linarith
  rw [hsub] at hcol
  have hh:‖u*A*v-F‖≤16*ε:=by
    change ‖fundamental (g x)*pathJet U X x p 1*fundamental (g x)⁻¹-
      actualOldMatrixAdditivePath432 Y x p‖≤16*ε
    norm_num [p,nativeSelectedFaceRoute] at hd ⊢
    exact hd
  exact hcol.trans (hn.trans hh)

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeCurvatureGaugeFlatDelta432
