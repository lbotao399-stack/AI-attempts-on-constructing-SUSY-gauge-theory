import Step05ActualNativeDescriptorUniformJet432
import Step05ActualNativeFixedOuterUniformPrice432

/-! The true rooted frame factor exp(-z(root)) exp(z(i)) P_i has
a fixed smooth matrix multiplication/compact exponential map. A
physical period changes only the inner read (z(root),z(i),P_i). -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeAdditiveAxialCurl851
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff Topology
local notation "C" => Fin 3→ℝ
abbrev RawTopNativeRootedFrameFactorInput432:=C×(C×Mat2)

def rawTopNativeFixedRootedFrameFactor432(p:RawTopNativeRootedFrameFactorInput432):Mat2:=
  rawTopNativeFixedColorFactor432 false p.1*rawTopNativeFixedColorFactor432 true p.2.1*p.2.2

theorem rawTopNativeFixedRootedFrameFactorSmooth432:
    ContDiff ℝ ⊤ rawTopNativeFixedRootedFrameFactor432:=by
  unfold rawTopNativeFixedRootedFrameFactor432
  exact (((rawTopNativeFixedColorFactorSmooth432 false).comp contDiff_fst).mul
    ((rawTopNativeFixedColorFactorSmooth432 true).comp (contDiff_fst.comp contDiff_snd))).mul
      (contDiff_snd.comp contDiff_snd)

theorem rawTopNativeFixedRootedFrameFactorExact432(z w:C)(P:SU2):
    rawTopNativeFixedRootedFrameFactor432 (z,(w,fundamental P))=
      fundamental ((actualFrameExpGroup z)⁻¹*actualFrameExpGroup w*P):=by
  unfold rawTopNativeFixedRootedFrameFactor432 rawTopNativeFixedColorFactor432
  simp only [Bool.false_eq_true,if_false,if_true,Prod.fst,Prod.snd]
  rw [←fund_mul,←fund_mul]

theorem rawTopNativeFixedRootedFrameFactorPrice432:
    ∃B:ℝ,1≤B∧∀(E:Type)[NormedAddCommGroup E][NormedSpace ℝ E],
      ∀(f:E→RawTopNativeRootedFrameFactorInput432)(x:E),f x=(0,(0,1))→
      ContDiffAt ℝ ⊤ f x→∀D:ℝ,1 ≤ D → 
      (∀ j : ℕ, 1 ≤ j → j ≤ 4 → ‖iteratedFDeriv ℝ j f x‖≤D^j)→
      ∀ k : ℕ, 1 ≤ k → k ≤ 4 → 
      ‖iteratedFDeriv ℝ k (rawTopNativeFixedRootedFrameFactor432∘f) x‖≤(B*D)^k:=
  rawTopNativeFixedOuterUniformPrice432 rawTopNativeFixedRootedFrameFactor432 (0,(0,1))
    rawTopNativeFixedRootedFrameFactorSmooth432.contDiffAt

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFixedRootedFrameFactorSmooth432
#print axioms Step17Source.Occupied.Marked.rawTopNativeFixedRootedFrameFactorExact432
#print axioms Step17Source.Occupied.Marked.rawTopNativeFixedRootedFrameFactorPrice432
