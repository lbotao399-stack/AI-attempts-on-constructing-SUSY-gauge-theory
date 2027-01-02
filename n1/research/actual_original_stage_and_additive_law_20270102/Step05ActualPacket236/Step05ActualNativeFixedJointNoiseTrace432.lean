import Step05ActualNativeFixedOuterUniformPrice432
import Step05ActualNativeBasedBankUniformJet432

/-! Literal fixed six-factor physical bond penalty. The input factors
are the original coarse strike, destination frame, destination center,
chosen predictor inverse, source center inverse and source frame
inverse (in that order). All costs below are on this fixed matrix
space, independent of fine/coarse periodic dimensions. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeAdditiveAxialCurl851
open scoped BigOperators Matrix Matrix.Norms.L2Operator ContDiff Topology
abbrev RawTopNativeJointNoiseFactors432 := Fin 6→Mat2

def rawTopNativeFixedJointNoiseTrace432 (u:RawTopNativeJointNoiseFactors432):ℝ:=
  2-(∑i:Fin 2,((u 0*u 1*u 2*u 3*u 4*u 5) i i).re)

theorem rawTopNativeFixedJointNoiseTraceSmooth432:
    ContDiff ℝ ⊤ rawTopNativeFixedJointNoiseTrace432:=by
  unfold rawTopNativeFixedJointNoiseTrace432
  apply ContDiff.sub contDiff_const
  apply ContDiff.sum
  intro i _
  have h:∀ j:Fin 6,ContDiff ℝ ⊤ (fun u:RawTopNativeJointNoiseFactors432=>u j):=fun j=>contDiff_apply ℝ Mat2 j
  have hp:=(((((h 0).mul (h 1)).mul (h 2)).mul (h 3)).mul (h 4)).mul (h 5)
  exact Complex.reCLM.contDiff.comp ((rawTopNativeMat2EntryCLM432 i i).contDiff.comp hp)

theorem rawTopNativeFixedJointNoiseTracePrice432:
    ∃C:ℝ,1≤C∧∀(E:Type)[NormedAddCommGroup E][NormedSpace ℝ E],
      ∀(f:E→RawTopNativeJointNoiseFactors432)(x:E),f x=(fun _=>1)→ContDiffAt ℝ ⊤ f x→
      ∀D:ℝ,1≤D→(∀ i : ℕ, 1 ≤ i → i ≤ 4 →  ‖iteratedFDeriv ℝ i f x‖≤D^i)→
      ∀ k : ℕ, 1 ≤ k → k ≤ 4 →  ‖iteratedFDeriv ℝ k (rawTopNativeFixedJointNoiseTrace432∘f) x‖≤(C*D)^k:=
  rawTopNativeFixedOuterUniformPrice432 rawTopNativeFixedJointNoiseTrace432 (fun _=>1)
    rawTopNativeFixedJointNoiseTraceSmooth432.contDiffAt
theorem rawTopNativeFixedJointNoiseTraceExact432 (U Φy cy Q cz Φz:SU2):
    rawTopNativeFixedJointNoiseTrace432
      ![fundamental U,fundamental Φz,fundamental cz,fundamental Q⁻¹,
        fundamental cy⁻¹,fundamental Φy⁻¹]=
      2-traceReal (fundamental (U*(Φy*(cy*Q*cz⁻¹)*Φz⁻¹)⁻¹)):=by
  unfold rawTopNativeFixedJointNoiseTrace432 traceReal Matrix.trace
  have he:fundamental (U*(Φy*(cy*Q*cz⁻¹)*Φz⁻¹)⁻¹)=
      fundamental U*fundamental Φz*fundamental cz*fundamental Q⁻¹*fundamental cy⁻¹*fundamental Φy⁻¹:=by
    rw [←fund_mul,←fund_mul,←fund_mul,←fund_mul,←fund_mul]
    congr 1
    group
  rw [he]
  simp [Complex.add_re,Fin.sum_univ_two]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFixedJointNoiseTraceSmooth432
#print axioms Step17Source.Occupied.Marked.rawTopNativeFixedJointNoiseTracePrice432

#print axioms Step17Source.Occupied.Marked.rawTopNativeFixedJointNoiseTraceExact432
