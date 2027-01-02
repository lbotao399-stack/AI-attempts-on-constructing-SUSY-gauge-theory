import ActualNativePhysicalStrongJetSeries432
import ActualNativeBareGroupedSignJetBudget432
namespace Step17Source.Occupied.Marked
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1500000
variable {m0:ℕ}[NeZero m0]{I J Read:Type}
variable {f:I→NativeSite m0}{g:J→NativeSite m0}{s:Read→NativeSite m0}{a:ℝ}
def actualNativePhysicalReachZero432(f:I→NativeSite m0)(g:J→NativeSite m0)(s:Read→NativeSite m0)(a:ℝ):
    ActualNativePhysicalPathReach432 (ActualCountableColorPath.zero:ActualCountableColorPath I J Read) f g s a:=
  ⟨fun i j p=>p.elim,fun i j p=>p.elim,fun i j p=>p.elim,fun i j p=>p.elim,fun i j p=>p.elim⟩

def actualNativePhysicalReachIf432(p:Prop)[dp:Decidable p]{A B:ActualCountableColorPath I I Read}
    (u:ActualNativePhysicalPathReach432 A f f s a)(v:ActualNativePhysicalPathReach432 B f f s a):
    ActualNativePhysicalPathReach432 (if p then A else B) f f s a:=match dp with
  | .isTrue hp=>u
  | .isFalse hp=>v
namespace ActualNativePhysicalStrongJetBudget432

theorem zero(f:I→NativeSite m0)(g:J→NativeSite m0)(s:Read→NativeSite m0)(a ν:ℝ):
    ActualNativePhysicalStrongJetBudget432 (actualNativePhysicalReachZero432 f g s a) actualNativePathZeroCommonEnvelope432 ν (0,0,0):=by
  have he:actualNativePhysicalStrongWeight432 (actualNativePhysicalReachZero432 f g s a) ν=(ActualCountableColorPath.zero:ActualCountableColorPath I J Read):=by
    unfold actualNativePhysicalStrongWeight432 actualNativeStrengthenedWeight432 ActualCountableColorPath.zero
    congr 1
    funext i j p
    exact p.elim
  constructor
  · convert (actualNativePathZeroAnyEnvelopeBudget432 (I:=I) (J:=J) (Read:=Read) actualNativePathZeroCommonEnvelope432.e0) using 1
    unfold actualNativePathEnvelopePriceBank432 actualNativePathWithCoeff432 actualNativePhysicalStrongWeight432 actualNativeStrengthenedWeight432 ActualCountableColorPath.zero
    congr 1 <;> try (funext i j p;exact p.elim)
  · convert (actualNativePathZeroAnyEnvelopeBudget432 (I:=I) (J:=J) (Read:=Read) actualNativePathZeroCommonEnvelope432.e1) using 1
    unfold actualNativePathEnvelopePriceBank432 actualNativePathWithCoeff432 actualNativePhysicalStrongWeight432 actualNativeStrengthenedWeight432 ActualCountableColorPath.zero
    congr 1 <;> try (funext i j p;exact p.elim)
  · convert (actualNativePathZeroAnyEnvelopeBudget432 (I:=I) (J:=J) (Read:=Read) actualNativePathZeroCommonEnvelope432.e2) using 1
    unfold actualNativePathEnvelopePriceBank432 actualNativePathWithCoeff432 actualNativePhysicalStrongWeight432 actualNativeStrengthenedWeight432 ActualCountableColorPath.zero
    congr 1 <;> try (funext i j p;exact p.elim)

theorem conditional(p:Prop)[dp:Decidable p]{A B:ActualCountableColorPath I I Read}
    (u:ActualNativePhysicalPathReach432 A f f s a)(v:ActualNativePhysicalPathReach432 B f f s a)
    (P:ActualNativeCommonPathJetEnvelope432 A)(Q:ActualNativeCommonPathJetEnvelope432 B)(ν:ℝ)(b c:ActualNativeJetTriple432)
    (hu:ActualNativePhysicalStrongJetBudget432 u P ν b)(hv:ActualNativePhysicalStrongJetBudget432 v Q ν c):
    ActualNativePhysicalStrongJetBudget432 (actualNativePhysicalReachIf432 p u v) (actualNativePathIfEnvelope432 p A B P Q) ν
      (if p then b else c):=by
  cases dp with
  | isTrue h=>exact hu
  | isFalse h=>exact hv

theorem mono{A:ActualCountableColorPath I J Read}(u:ActualNativePhysicalPathReach432 A f g s a)
    (P:ActualNativeCommonPathJetEnvelope432 A)(ν:ℝ)(b c:ActualNativeJetTriple432)
    (hu:ActualNativePhysicalStrongJetBudget432 u P ν b)(h0:b.1≤c.1)(h1:b.2.1≤c.2.1)(h2:b.2.2≤c.2.2):
    ActualNativePhysicalStrongJetBudget432 u P ν c:=
  ⟨actualNativePathBudgetMono432 _ _ _ hu.value h0,actualNativePathBudgetMono432 _ _ _ hu.first h1,actualNativePathBudgetMono432 _ _ _ hu.second h2⟩

theorem truncatedSeries{A:ℕ→ActualCountableColorPath I J Read}
    (u:∀r,ActualNativePhysicalPathReach432 (A r) f g s a)(P:∀r,ActualNativeCommonPathJetEnvelope432 (A r))
    (ν:ℝ)(k:ℕ)(b:ℕ→ActualNativeJetTriple432)(c:ℕ→ℂ)(hc:∀r,‖c r‖≤1)
    (h:∀r,ActualNativePhysicalStrongJetBudget432 (u r) (P r) ν (if r<k then b r else (0,0,0))):
    ActualNativePhysicalStrongJetBudget432 (ActualNativePhysicalPathReach432.series c u)
      (actualNativePathSeriesCommonEnvelope432 A c P) ν
      (∑r∈Finset.range k,(b r).1,∑r∈Finset.range k,(b r).2.1,∑r∈Finset.range k,(b r).2.2):=by
  let V:=fun r=>actualNativePhysicalStrongWeight432 (u r) ν
  let Q:=fun r=>actualNativeStrengthenedCommonEnvelope432 (A r) (P r) (fun i j p=>((u r).len i j p:ℝ)) ν
  have h0:=actualNativeTruncatedSeriesBudget432 V c (fun r=>(Q r).e0) k (fun r=>(b r).1) hc (fun r=>by by_cases hr:r<k <;> simpa [hr,V,Q] using (h r).value)
  have h1:=actualNativeTruncatedSeriesBudget432 V c (fun r=>(Q r).e1) k (fun r=>(b r).2.1) hc (fun r=>by by_cases hr:r<k <;> simpa [hr,V,Q] using (h r).first)
  have h2:=actualNativeTruncatedSeriesBudget432 V c (fun r=>(Q r).e2) k (fun r=>(b r).2.2) hc (fun r=>by by_cases hr:r<k <;> simpa [hr,V,Q] using (h r).second)
  exact ⟨h0,h1,h2⟩
end ActualNativePhysicalStrongJetBudget432
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualNativePhysicalStrongJetBudget432.zero
#print axioms Step17Source.Occupied.Marked.ActualNativePhysicalStrongJetBudget432.conditional
#print axioms Step17Source.Occupied.Marked.ActualNativePhysicalStrongJetBudget432.truncatedSeries
