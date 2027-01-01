import ActualOldNativeDetTailHalfReserve432
import ActualOldNativeRatioHalfReserve432
/-! One common fixed-stage determinant tail radius; the actual
physical M0 and common weighted exponent unchanged. Gives both
window-tail shifted and covariance-tail u=0 convergence reserves. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
theorem actualOldNativeDetBothTailHalfReserve432
    (M0 ρ γ B KR S:ℝ)(hM:0<M0)(hρ:0<ρ)(hγ:0<γ)(hB:0≤B)(hKR:0≤KR)(hS:0≤S):
    ∃r0:ℝ,200≤r0∧∀r:ℝ,r0≤r→
      let σ:=min (ρ/2) (γ/4)
      let KE:=Real.exp (-σ*(r/25))*B*KR
      let K:=M0⁻¹*KR
      let ε:=Real.exp (-σ*(r/25))*(B*K)
      K*ε≤1/(2*M0)∧Real.sqrt (B*(K*ε))*S≤1/2∧Real.sqrt (KE/M0)*S≤1/2:=by
  obtain ⟨rW,hrW,hW⟩:=actualOldNativeDetTailHalfReserve432 M0 ρ γ B KR S hM hρ hγ hB hKR hS
  obtain ⟨rC,hrC,hC⟩:=actualOldNativeRatioHalfReserve432 M0 ρ γ B (M0⁻¹*KR) S hM hρ hγ hB (by positivity) hS
  refine ⟨max rW rC,hrW.trans (le_max_left _ _),?_⟩
  intro r hr
  exact ⟨(hC r ((le_max_right _ _).trans hr)).1,(hC r ((le_max_right _ _).trans hr)).2,
    hW r ((le_max_left _ _).trans hr)⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetBothTailHalfReserve432
