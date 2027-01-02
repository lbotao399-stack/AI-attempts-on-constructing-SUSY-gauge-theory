import ActualNativePhysicalStrongJetBasic432
import ActualNativePathCommonJetSeries432
namespace Step17Source.Occupied.Marked
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
variable {m0:ℕ}[NeZero m0]{I J Read:Type}
variable {f:I→NativeSite m0}{g:J→NativeSite m0}{s:Read→NativeSite m0}{a:ℝ}
namespace ActualNativePhysicalStrongJetBudget432

theorem pow [DecidableEq I]{A:ActualCountableColorPath I I Read}
    (u:ActualNativePhysicalPathReach432 A f f s a)(P:ActualNativeCommonPathJetEnvelope432 A)(ν:ℝ)(b:ActualNativeJetTriple432)
    (hu:ActualNativePhysicalStrongJetBudget432 u P ν b):∀k:ℕ,
    ActualNativePhysicalStrongJetBudget432 (u.pow k) (actualNativePathPowCommonJetEnvelope432 A P k) ν
      (actualNativePathJetRecurrence432 b.1 b.2.1 b.2.2 k):=by
  intro k
  induction k with
  | zero=>exact one f s a ν
  | succ k ih=>exact mul _ _ _ _ _ _ _ hu ih

/-- Summing the actual common stronger occurrence prices; the
countable degree tag is retained literally, with no new path cast. -/
theorem series {A:ℕ→ActualCountableColorPath I J Read}
    (u:∀k,ActualNativePhysicalPathReach432 (A k) f g s a)
    (P:∀k,ActualNativeCommonPathJetEnvelope432 (A k))(ν:ℝ)
    (b:ActualNativeJetTriple432)(c:ℕ→ℂ)(hc:∀k,‖c k‖≤1)
    (h:∀k,ActualNativePhysicalStrongJetBudget432 (u k) (P k) ν
      (b.1*(1/2:ℝ≥0∞)^k,b.2.1*(1/2:ℝ≥0∞)^k,b.2.2*(1/2:ℝ≥0∞)^k)):
    ActualNativePhysicalStrongJetBudget432 (ActualNativePhysicalPathReach432.series c u)
      (actualNativePathSeriesCommonEnvelope432 A c P) ν (2*b.1,2*b.2.1,2*b.2.2):=by
  let V:=fun k=>actualNativePhysicalStrongWeight432 (u k) ν
  let Q:=fun k=>actualNativeStrengthenedCommonEnvelope432 (A k) (P k) (fun i j p=>((u k).len i j p:ℝ)) ν
  have h0:=actualNativePathSeriesCommonBudget432 V c (fun k=>(Q k).e0) b.1 hc (fun k=>(h k).value)
  have h1:=actualNativePathSeriesCommonBudget432 V c (fun k=>(Q k).e1) b.2.1 hc (fun k=>(h k).first)
  have h2:=actualNativePathSeriesCommonBudget432 V c (fun k=>(Q k).e2) b.2.2 hc (fun k=>(h k).second)
  exact ⟨h0,h1,h2⟩

theorem quarterBinomial [DecidableEq I]{A:ActualCountableColorPath I I Read}
    (u:ActualNativePhysicalPathReach432 A f f s a)(P:ActualNativeCommonPathJetEnvelope432 A)(ν:ℝ)(b c:ℝ≥0∞)
    (hu:ActualNativePhysicalStrongJetBudget432 u P ν (1/4,b,c)):
    ActualNativePhysicalStrongJetBudget432 (ActualNativePhysicalPathReach432.series actualOldNativeBandBinomialCoefficient432 u.pow)
      (actualNativePathSeriesCommonEnvelope432 A.pow actualOldNativeBandBinomialCoefficient432 (actualNativePathPowCommonJetEnvelope432 A P)) ν
      (2,2*(4*b),2*(4*c+32*b^2)):=by
  have hp:=pow u P ν (1/4,b,c) hu
  have hb:∀k,ActualNativePhysicalStrongJetBudget432 (u.pow k) (actualNativePathPowCommonJetEnvelope432 A P k) ν
      ((1:ℝ≥0∞)*(1/2:ℝ≥0∞)^k,(4*b)*(1/2:ℝ≥0∞)^k,(4*c+32*b^2)*(1/2:ℝ≥0∞)^k):=by
    intro k
    have h:=hp k
    have hq:=actualNativeQuarterPathJetRecurrence432 b c k
    exact ⟨actualNativePathBudgetMono432 _ _ _ h.value (by simpa using hq.1),
      actualNativePathBudgetMono432 _ _ _ h.first hq.2.1,
      actualNativePathBudgetMono432 _ _ _ h.second hq.2.2⟩
  simpa only [mul_one] using series u.pow (actualNativePathPowCommonJetEnvelope432 A P) ν (1,4*b,4*c+32*b^2)
    actualOldNativeBandBinomialCoefficient432 actualOldNativeBandBinomialNorm432 hb
end ActualNativePhysicalStrongJetBudget432
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualNativePhysicalStrongJetBudget432.pow
#print axioms Step17Source.Occupied.Marked.ActualNativePhysicalStrongJetBudget432.series
#print axioms Step17Source.Occupied.Marked.ActualNativePhysicalStrongJetBudget432.quarterBinomial
