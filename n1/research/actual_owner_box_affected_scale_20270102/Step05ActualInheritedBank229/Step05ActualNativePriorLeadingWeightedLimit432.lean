import Step05ActualNativePriorLeadingRootTsumEq432
import Step05ActualNativePinnedRootSumRelativeMass432
import Step05ActualNativePinnedPeriodLimit432

/-! Actual original leading inherited C3/C4 complete physical
limiting coefficient bank now has a genuine relative-coordinate
exponential weighted mass at every fixed first slot. The limit
comes from the exact original moving finite tensor, not a fitted
cover function. Original prior weighted hBank is explicit. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Topology Matrix.Norms.L2Operator
open Filter

def rawTopNativePriorLeadingC3FullRootArray432(bank:RawTopDirectC3Bank432)(n:ℕ)
    (q:Fin 3→RawTopNativePhysicalJetSlot432 (n+1)):ℝ:=
  letI:NeZero (n+1):=⟨Nat.succ_ne_zero n⟩
  let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩
  ∑x:Site N.val,rawTopNativeActualC3PriorLeadingTensor432 bank x q

theorem rawTopNativeActualPriorLeadingC3WeightedLimit432(η:ℝ)(hη:0<η)(bank:RawTopDirectC3Bank432)
    (hBank:rawTopActualC3PriorWeighted432 bank η)(e:Fin 4)(c:Fin 3):
    let ρ:=rawTopNativeJetAbsorbRate432 η 1
    let C:=(rawTopNativePriorLeadingUniformLeafCap432 η)^3*
      (∑'a:RawTopActualC3Label432×(Fin 2→LiftVector),|bank a.2 a.1.1 a.1.2| *
        Real.exp (η*(rawTopActualC3RouteLength432 a.2:ℝ)))
    let q0:RawTopNativeLiftedJetSlot432:=((0,e),c)
    ∃K:(Fin 3→RawTopNativeLiftedJetSlot432)→ℝ,
      (∀z,Tendsto (fun n:ℕ=>letI:NeZero (n+1):=⟨Nat.succ_ne_zero n⟩
        rawTopNativePriorLeadingC3FullRootArray432 bank n (rawTopNativePeriodizedNumberedLabels432 3 (n+1) z)) atTop (𝓝 (K z)))∧
      Summable (fun z=>Real.exp ((ρ/4)/4*rawTopNativeLiftedRelativeLength432 z)* |if z 0=q0 then K z else 0|)∧
      (∑'z,Real.exp ((ρ/4)/4*rawTopNativeLiftedRelativeLength432 z)* |if z 0=q0 then K z else 0|)≤C:=by
  classical
  intro ρ C q0
  let F:=rawTopNativePriorLeadingC3FullRootArray432 bank
  have hρ:0<ρ:=by unfold ρ rawTopNativeJetAbsorbRate432;positivity
  have hLim(z:Fin 3→RawTopNativeLiftedJetSlot432):∃v:ℝ,Tendsto
      (fun n:ℕ=>letI:NeZero (n+1):=⟨Nat.succ_ne_zero n⟩
        F n (rawTopNativePeriodizedNumberedLabels432 3 (n+1) z)) atTop (𝓝 v):=by
    obtain ⟨K,hK,hEvent,hLimit⟩:=rawTopNativeActualC3PriorLeadingCoverLimit432 η hη bank hBank z
    refine ⟨∑'a,K a,?_⟩
    have he:(fun n:ℕ=>letI:NeZero (n+1):=⟨Nat.succ_ne_zero n⟩
      F n (rawTopNativePeriodizedNumberedLabels432 3 (n+1) z))=
        (fun n=>∑'a:RawTopActualC3Label432×(Fin 2→LiftVector),bank a.2 a.1.1 a.1.2*
          rawTopNativePriorLeadingPeriodizedC3Root432 a.2 a.1.1 a.1.2 z n):=by
      funext n
      exact rawTopNativeActualC3PriorLeadingRootTsumEq432 η hη bank hBank z n
    rw [he]
    exact hLimit
  let K:=fun z=>Classical.choose (hLim z)
  refine ⟨K,fun z=>Classical.choose_spec (hLim z),?_⟩
  have hFin(n:ℕ):letI:NeZero (n+1):=⟨Nat.succ_ne_zero n⟩
      ∑q:Fin 3→RawTopNativePhysicalJetSlot432 (n+1),rawTopNativePhysicalRelativeWeight432 (ρ/4) q*
        |if q 0=rawTopNativePeriodizeLiftJet432 q0 then F n q else 0|≤C:=by
    letI:NeZero (n+1):=⟨Nat.succ_ne_zero n⟩
    letI:PseudoMetricSpace (NativeSite (n+1)):=nativeCoarseMetric (n+1)
    let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩
    let p0:=rawTopNativePeriodizeLiftJet432 (n:=n+1) q0
    let T:=rawTopNativeActualC3PriorLeadingTensor432 (N:=N) bank
    have hMass:=(rawTopNativeActualC3PriorLeadingTensorMass432 (N:=N) (M:=N) 1 (by simp) η hη bank hBank).2 (0:Fin 3) p0
    have hOne(t:Site (n+1)):nativeCenteredParent (m:=n+1) 1 t=toNativeSite t:=by
      funext j
      unfold nativeCenteredParent toNativeSite
      simp
    change (∑x:Site (n+1),∑ q:Fin 3→RawTopNativePhysicalJetSlot432 (n+1),if q 0=p0 then
      (∏t:Fin 3,Real.exp (ρ*dist (nativeCenteredParent (m:=n+1) 1 x)
        (nativeCenteredParent (m:=n+1) 1 (q t).1.1)))* |T x q| else 0)≤C at hMass
    simp_rw [hOne] at hMass
    have h:=rawTopNativePinnedRootSumRelativeMass432 ρ C hρ.le
      (fun x:Site (n+1)=>toNativeSite x) (fun q:RawTopNativePhysicalJetSlot432 (n+1)=>toNativeSite q.1.1)
      T (0:Fin 3) p0 hMass
    refine (le_of_eq ?_).trans h
    apply Finset.sum_congr rfl
    intro q _
    unfold rawTopNativePhysicalRelativeWeight432
    by_cases hh:q 0=p0
    · simp only [p0] at hh
      simp only [hh,if_pos,F,rawTopNativePriorLeadingC3FullRootArray432,p0,q0,rawTopNativePeriodizeLiftJet432,N,T,Nat.reduceAdd,Nat.cast_ofNat]
      congr 1 <;> first | rfl | (apply Finset.prod_congr rfl;intro i _;rfl) | (congr 1;apply Finset.sum_congr rfl;intro i _;rfl)
    · have hn:q 0≠((rawTopNativePeriodizeLiftSite432 (n:=n+1) 0,e),c):=hh
      simp only [p0,q0,rawTopNativePeriodizeLiftJet432,hn,if_false,abs_zero,mul_zero]
  exact rawTopNativePinnedPeriodLimit432 (ρ/4) C (by positivity) (0:Fin 3) q0 F K hFin (fun z=>Classical.choose_spec (hLim z))

def rawTopNativePriorLeadingC4FullRootArray432(bank:RawTopDirectC4Bank432)(n:ℕ)
    (q:Fin 4→RawTopNativePhysicalJetSlot432 (n+1)):ℝ:=
  letI:NeZero (n+1):=⟨Nat.succ_ne_zero n⟩
  let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩
  ∑x:Site N.val,rawTopNativeActualC4PriorLeadingTensor432 bank x q

theorem rawTopNativeActualPriorLeadingC4WeightedLimit432(η:ℝ)(hη:0<η)(bank:RawTopDirectC4Bank432)
    (hBank:rawTopActualC4PriorWeighted432 bank η)(e:Fin 4)(c:Fin 3):
    let ρ:=rawTopNativeJetAbsorbRate432 η 1
    let C:=(rawTopNativePriorLeadingUniformLeafCap432 η)^4*
      (∑'a:RawTopActualC4Label432×(Fin 3→LiftVector),|bank a.2 a.1.1 a.1.2| *
        Real.exp (η*(rawTopActualC4RouteLength432 a.2:ℝ)))
    let q0:RawTopNativeLiftedJetSlot432:=((0,e),c)
    ∃K:(Fin 4→RawTopNativeLiftedJetSlot432)→ℝ,
      (∀z,Tendsto (fun n:ℕ=>letI:NeZero (n+1):=⟨Nat.succ_ne_zero n⟩
        rawTopNativePriorLeadingC4FullRootArray432 bank n (rawTopNativePeriodizedNumberedLabels432 4 (n+1) z)) atTop (𝓝 (K z)))∧
      Summable (fun z=>Real.exp ((ρ/5)/4*rawTopNativeLiftedRelativeLength432 z)* |if z 0=q0 then K z else 0|)∧
      (∑'z,Real.exp ((ρ/5)/4*rawTopNativeLiftedRelativeLength432 z)* |if z 0=q0 then K z else 0|)≤C:=by
  classical
  intro ρ C q0
  let F:=rawTopNativePriorLeadingC4FullRootArray432 bank
  have hρ:0<ρ:=by unfold ρ rawTopNativeJetAbsorbRate432;positivity
  have hLim(z:Fin 4→RawTopNativeLiftedJetSlot432):∃v:ℝ,Tendsto
      (fun n:ℕ=>letI:NeZero (n+1):=⟨Nat.succ_ne_zero n⟩
        F n (rawTopNativePeriodizedNumberedLabels432 4 (n+1) z)) atTop (𝓝 v):=by
    obtain ⟨K,hK,hEvent,hLimit⟩:=rawTopNativeActualC4PriorLeadingCoverLimit432 η hη bank hBank z
    refine ⟨∑'a,K a,?_⟩
    have he:(fun n:ℕ=>letI:NeZero (n+1):=⟨Nat.succ_ne_zero n⟩
      F n (rawTopNativePeriodizedNumberedLabels432 4 (n+1) z))=
        (fun n=>∑'a:RawTopActualC4Label432×(Fin 3→LiftVector),bank a.2 a.1.1 a.1.2*
          rawTopNativePriorLeadingPeriodizedC4Root432 a.2 a.1.1 a.1.2 z n):=by
      funext n
      exact rawTopNativeActualC4PriorLeadingRootTsumEq432 η hη bank hBank z n
    rw [he]
    exact hLimit
  let K:=fun z=>Classical.choose (hLim z)
  refine ⟨K,fun z=>Classical.choose_spec (hLim z),?_⟩
  have hFin(n:ℕ):letI:NeZero (n+1):=⟨Nat.succ_ne_zero n⟩
      ∑q:Fin 4→RawTopNativePhysicalJetSlot432 (n+1),rawTopNativePhysicalRelativeWeight432 (ρ/5) q*
        |if q 0=rawTopNativePeriodizeLiftJet432 q0 then F n q else 0|≤C:=by
    letI:NeZero (n+1):=⟨Nat.succ_ne_zero n⟩
    letI:PseudoMetricSpace (NativeSite (n+1)):=nativeCoarseMetric (n+1)
    let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩
    let p0:=rawTopNativePeriodizeLiftJet432 (n:=n+1) q0
    let T:=rawTopNativeActualC4PriorLeadingTensor432 (N:=N) bank
    have hMass:=(rawTopNativeActualC4PriorLeadingTensorMass432 (N:=N) (M:=N) 1 (by simp) η hη bank hBank).2 (0:Fin 4) p0
    have hOne(t:Site (n+1)):nativeCenteredParent (m:=n+1) 1 t=toNativeSite t:=by
      funext j
      unfold nativeCenteredParent toNativeSite
      simp
    change (∑x:Site (n+1),∑ q:Fin 4→RawTopNativePhysicalJetSlot432 (n+1),if q 0=p0 then
      (∏t:Fin 4,Real.exp (ρ*dist (nativeCenteredParent (m:=n+1) 1 x)
        (nativeCenteredParent (m:=n+1) 1 (q t).1.1)))* |T x q| else 0)≤C at hMass
    simp_rw [hOne] at hMass
    have h:=rawTopNativePinnedRootSumRelativeMass432 ρ C hρ.le
      (fun x:Site (n+1)=>toNativeSite x) (fun q:RawTopNativePhysicalJetSlot432 (n+1)=>toNativeSite q.1.1)
      T (0:Fin 4) p0 hMass
    refine (le_of_eq ?_).trans h
    apply Finset.sum_congr rfl
    intro q _
    unfold rawTopNativePhysicalRelativeWeight432
    by_cases hh:q 0=p0
    · simp only [p0] at hh
      simp only [hh,if_pos,F,rawTopNativePriorLeadingC4FullRootArray432,p0,q0,rawTopNativePeriodizeLiftJet432,N,T,Nat.reduceAdd,Nat.cast_ofNat]
      congr 1 <;> first | rfl | (apply Finset.prod_congr rfl;intro i _;rfl) | (congr 1;apply Finset.sum_congr rfl;intro i _;rfl)
    · have hn:q 0≠((rawTopNativePeriodizeLiftSite432 (n:=n+1) 0,e),c):=hh
      simp only [p0,q0,rawTopNativePeriodizeLiftJet432,hn,if_false,abs_zero,mul_zero]
  exact rawTopNativePinnedPeriodLimit432 (ρ/5) C (by positivity) (0:Fin 4) q0 F K hFin (fun z=>Classical.choose_spec (hLim z))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualPriorLeadingC3WeightedLimit432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualPriorLeadingC4WeightedLimit432
