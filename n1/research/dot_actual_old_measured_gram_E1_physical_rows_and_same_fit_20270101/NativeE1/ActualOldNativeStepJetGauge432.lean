import OriginalActualNativePathJetPrice851

/-! Literal local gauge transformation on the actual native
stored link and left tangent; negative read retains predecessor
and right strike. -/
namespace XuGap.ActualNativePathJetPrice851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators Matrix.Norms.L2Operator
noncomputable section
variable {n:ℕ}[NeZero n]

def actualOldJetGaugeField432(g:Site n→SU2)(U:Config n):Config n:=
  fun e=>g e.1*U e*(g (advance e.1 e.2))⁻¹

def actualOldJetGaugeTangent432(g:Site n→SU2)(X:Link n→Mat2):Link n→Mat2:=
  fun e=>fundamental (g e.1)*X e*fundamental ((g e.1)⁻¹)

theorem actualOldFundInvProduct432(u:SU2):fundamental u*fundamental u⁻¹=1:=by
  rw [fund_inv,fund_unitaryR]

theorem actualOldFundProductInv432(u:SU2):fundamental u⁻¹*fundamental u=1:=by
  rw [fund_inv,fund_unitaryL]

theorem actualOldStepJetGaugeZero432(g:Site n→SU2)(U:Config n)(X:Link n→Mat2)(x:Site n)(s:Step):
    stepJet (actualOldJetGaugeField432 g U) (actualOldJetGaugeTangent432 g X) x s 0=
      fundamental (g x)*stepJet U X x s 0*fundamental ((g (stepEnd x s))⁻¹):=by
  cases s with
  | inl j=>simp [stepJet,actualOldJetGaugeField432,stepEnd,fund_mul]
  | inr j=>
    simp [stepJet,actualOldJetGaugeField432,stepEnd,mul_inv_rev,advance_retreat,fund_mul,mul_assoc]

theorem actualOldStepJetGaugeOne432(g:Site n→SU2)(U:Config n)(X:Link n→Mat2)(x:Site n)(s:Step):
    stepJet (actualOldJetGaugeField432 g U) (actualOldJetGaugeTangent432 g X) x s 1=
      fundamental (g x)*stepJet U X x s 1*fundamental ((g (stepEnd x s))⁻¹):=by
  cases s with
  | inl j=>
    simp only [stepJet,pow_one,stepEnd,actualOldJetGaugeField432,actualOldJetGaugeTangent432,fund_mul]
    rw [show fundamental (g x)*X (x,j)*fundamental (g x)⁻¹*
      (fundamental (g x)*fundamental (U (x,j))*fundamental (g (advance x j))⁻¹)=
        fundamental (g x)*X (x,j)*(fundamental (g x)⁻¹*fundamental (g x))*
          fundamental (U (x,j))*fundamental (g (advance x j))⁻¹ by noncomm_ring,
      actualOldFundProductInv432,mul_one]
    noncomm_ring
  | inr j=>
    simp only [stepJet,pow_one,stepEnd,actualOldJetGaugeField432,actualOldJetGaugeTangent432,
      mul_inv_rev,inv_inv,advance_retreat,fund_mul]
    rw [show
      fundamental (g x)*(fundamental (U (retreat x j,j))⁻¹*fundamental (g (retreat x j))⁻¹)*
        -(fundamental (g (retreat x j))*X (retreat x j,j)*fundamental (g (retreat x j))⁻¹)=
      -(fundamental (g x)*fundamental (U (retreat x j,j))⁻¹*
        (fundamental (g (retreat x j))⁻¹*fundamental (g (retreat x j)))*
         X (retreat x j,j)*fundamental (g (retreat x j))⁻¹) by noncomm_ring,
      actualOldFundProductInv432,mul_one]
    noncomm_ring

end
end XuGap.ActualNativePathJetPrice851
#print axioms XuGap.ActualNativePathJetPrice851.actualOldStepJetGaugeOne432
