import ActualOldNativeRatioCoupledCoverReserve432
import ActualOldNativeRatioCoverPolynomialReserve432
/-! Exact rare determinant half-prefactors: both original window and
covariance tails have a mandatory residual factor exp(-σr/50) after
square root. The physical b-ball polynomial is paid by the same spare,
not by a new volume factor or a nonrare determinant baseline. -/
namespace Step17Source.Occupied.Marked
noncomputable section
theorem actualOldNativeDetRareSqrtExact432(C σ r:ℝ)(hC:0≤C):
    Real.sqrt (C*Real.exp (-σ*(r/25)))=Real.sqrt C*Real.exp (-σ*(r/50)):=by
  have h0:0≤Real.sqrt C*Real.exp (-σ*(r/50)):=by positivity
  have h1:(Real.sqrt C*Real.exp (-σ*(r/50)))^2=C*Real.exp (-σ*(r/25)):=by
    rw [mul_pow,Real.sq_sqrt hC,pow_two (Real.exp _),←Real.exp_add]
    congr 2;ring
  rw [←h1,Real.sqrt_sq h0]
theorem actualOldNativeDetRareWindowScalarExact432(B KR M0 Sh σ r:ℝ)(hB:0≤B)(hKR:0≤KR)(hM:0<M0):
    let KE:=Real.exp (-σ*(r/25))*B*KR
    Real.sqrt (KR*KE/M0)*Sh=(Real.sqrt (KR*(B*KR)/M0)*Sh)*Real.exp (-σ*(r/50))∧
    Real.sqrt (KE/M0)*Sh=(Real.sqrt (B*KR/M0)*Sh)*Real.exp (-σ*(r/50)):=by
  intro KE
  constructor
  · rw [show KR*KE/M0=(KR*(B*KR)/M0)*Real.exp (-σ*(r/25)) by unfold KE;ring,
      actualOldNativeDetRareSqrtExact432 _ σ r (by positivity)]
    ring
  · rw [show KE/M0=(B*KR/M0)*Real.exp (-σ*(r/25)) by unfold KE;ring,
      actualOldNativeDetRareSqrtExact432 _ σ r (by positivity)]
    ring
theorem actualOldNativeDetRareCovScalarExact432(B K Sh σ r:ℝ)(hB:0≤B)(hK:0≤K):
    let ε:=Real.exp (-σ*(r/25))*(B*K)
    Real.sqrt (B*(K*ε))=(B*K)*Real.exp (-σ*(r/50))∧
    Real.sqrt (B*(K*ε))*Sh=(B*K*Sh)*Real.exp (-σ*(r/50)):=by
  intro ε
  exact ⟨by simpa only [mul_one] using actualOldNativeRatioHalfScalarExact432 B K 1 σ r hB hK,
    actualOldNativeRatioHalfScalarExact432 B K Sh σ r hB hK⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetRareWindowScalarExact432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetRareCovScalarExact432
