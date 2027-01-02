import Step05ActualNativePriorFixedRootWordLimits432
import Step05ActualNativePriorLeadingCoverLimit432
import Step05ActualNativePriorQuarticCoverLimit432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Topology
open Filter
set_option maxHeartbeats 2000000

theorem rawTopNativeSingleRootPointMass432{X S:Type}[Fintype S][DecidableEq S]{k:ℕ}
    (F:X→(Fin k→S)→ℝ)(w:X→(Fin k→S)→ℝ)(B:ℝ)(x:X)(q:Fin k→S)
    (hw:∀u,1≤w x u)(hMass:(∑u:Fin k→S,|F x u| * w x u)≤B):
    |F x q|≤B:=by
  refine (le_mul_of_one_le_right (abs_nonneg _) (hw q)).trans ?_
  exact (Finset.single_le_sum (f:=fun u:Fin k→S=>|F x u| *w x u)
    (fun u _=>mul_nonneg (abs_nonneg _) (by linarith [hw u])) (Finset.mem_univ q)).trans hMass

theorem rawTopNativeC3PriorLeadingFixedRootCauchy432(η:ℝ)(hη:0<η)(bank:RawTopDirectC3Bank432)
    (hBank:rawTopActualC3PriorWeighted432 bank η)(x:LiftVector)(q:Fin 3→RawTopNativeLiftedJetSlot432):
    CauchySeq (fun n:ℕ=>let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩;letI:NeZero N.val:=⟨N.ne_zero⟩
      rawTopNativeActualC3PriorLeadingTensor432 (N:=N) bank (rawTopNativePeriodizeLiftSite432 (n:=N.val) x)
        (fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t))):=by
  classical
  let I:=RawTopActualC3Label432×(Fin 2→LiftVector)
  let F:=fun n (a:I)=>let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩;letI:NeZero N.val:=⟨N.ne_zero⟩
    bank a.2 a.1.1 a.1.2*rawTopNativeC3PriorLeadingRootTensor432 N (rawTopNativePeriodizeLiftSite432 (n:=N.val) x)
      a.2 a.1.1 a.1.2 (fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t))
  let C:ℝ:=(rawTopNativePriorLeadingUniformLeafCap432 η)^3
  let a:=fun z:I=>|bank z.2 z.1.1 z.1.2| *Real.exp (η*(rawTopActualC3RouteLength432 z.2:ℝ))
  have ha:Summable a:=by
    apply (summable_prod_of_nonneg (fun z:I=>by unfold a;positivity)).mpr
    refine ⟨?_,(hasSum_fintype _).summable⟩
    intro p
    apply Summable.of_nonneg_of_le (fun _=>by unfold a;positivity) _ (hBank p)
    intro z
    unfold a
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith
  have hDom:∀n z,|F n z|≤C*a z:=by
    intro n z
    let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩
    letI:NeZero N.val:=⟨N.ne_zero⟩
    letI:PseudoMetricSpace (NativeSite N.val):=nativeCoarseMetric N.val
    let V:=fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t)
    let X:=rawTopNativePeriodizeLiftSite432 (n:=N.val) x
    let G:=fun x:Site N.val=>rawTopNativeC3PriorLeadingRootTensor432 N x z.2 z.1.1 z.1.2
    let ρ:=rawTopNativeJetAbsorbRate432 η 1
    let w:=rawTopNativePriorTensorWeight432 (N:=N) (M:=N) (k:=3) 1 ρ
    have hw:∀v,1≤w X v:=by
      intro v
      unfold w rawTopNativePriorTensorWeight432
      calc
        (1:ℝ)=∏t:Fin 3,(1:ℝ):=by simp
        _≤_:=Finset.prod_le_prod (fun _ _=>by norm_num) (fun _ _=>Real.one_le_exp (mul_nonneg (by unfold ρ rawTopNativeJetAbsorbRate432;positivity) dist_nonneg))
    have hMass:=(rawTopNativeC3PriorLeadingCoverMass432 (N:=N) (M:=N) 1 (by simp) η hη z.2 z.1.1 z.1.2).1 X
    have hM:(∑v:Fin 3→RawTopNativePhysicalJetSlot432 N.val,|G X v| * w X v)≤C*Real.exp (η*(rawTopActualC3RouteLength432 z.2:ℝ)):=by
      simpa only [G,w,rawTopNativePriorTensorWeight432,C,ρ] using hMass
    have hP:=rawTopNativeSingleRootPointMass432 G w _ X V hw hM
    change |bank z.2 z.1.1 z.1.2*G X V|≤C*a z
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hP (abs_nonneg _)).trans_eq (by unfold a;ring)
  have hStable:∀z,∃b:ℕ,∀n≥b,F n z=F b z:=by
    intro z
    obtain ⟨b,hb⟩:=rawTopNativePriorLeadingFixedRootEventually432 x z.2 z.1.1 z.1.2 q
    refine ⟨b,?_⟩
    intro n hn
    exact congrArg (fun u:ℝ=>bank z.2 z.1.1 z.1.2*u) (hb n hn)
  obtain ⟨K,_,_,hK⟩:=rawTopNativeStableCoverSumLimit432 F (fun z=>C*a z) (ha.mul_left C) hDom hStable
  exact hK.cauchySeq

theorem rawTopNativeC4PriorLeadingFixedRootCauchy432(η:ℝ)(hη:0<η)(bank:RawTopDirectC4Bank432)
    (hBank:rawTopActualC4PriorWeighted432 bank η)(x:LiftVector)(q:Fin 4→RawTopNativeLiftedJetSlot432):
    CauchySeq (fun n:ℕ=>let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩;letI:NeZero N.val:=⟨N.ne_zero⟩
      rawTopNativeActualC4PriorLeadingTensor432 (N:=N) bank (rawTopNativePeriodizeLiftSite432 (n:=N.val) x)
        (fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t))):=by
  classical
  let I:=RawTopActualC4Label432×(Fin 3→LiftVector)
  let F:=fun n (a:I)=>let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩;letI:NeZero N.val:=⟨N.ne_zero⟩
    bank a.2 a.1.1 a.1.2*rawTopNativeC4PriorLeadingRootTensor432 N (rawTopNativePeriodizeLiftSite432 (n:=N.val) x)
      a.2 a.1.1 a.1.2 (fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t))
  let C:ℝ:=(rawTopNativePriorLeadingUniformLeafCap432 η)^4
  let a:=fun z:I=>|bank z.2 z.1.1 z.1.2| *Real.exp (η*(rawTopActualC4RouteLength432 z.2:ℝ))
  have ha:Summable a:=by
    apply (summable_prod_of_nonneg (fun z:I=>by unfold a;positivity)).mpr
    refine ⟨?_,(hasSum_fintype _).summable⟩
    intro p
    apply Summable.of_nonneg_of_le (fun _=>by unfold a;positivity) _ (hBank p)
    intro z
    unfold a
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith
  have hDom:∀n z,|F n z|≤C*a z:=by
    intro n z
    let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩
    letI:NeZero N.val:=⟨N.ne_zero⟩
    letI:PseudoMetricSpace (NativeSite N.val):=nativeCoarseMetric N.val
    let V:=fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t)
    let X:=rawTopNativePeriodizeLiftSite432 (n:=N.val) x
    let G:=fun x:Site N.val=>rawTopNativeC4PriorLeadingRootTensor432 N x z.2 z.1.1 z.1.2
    let ρ:=rawTopNativeJetAbsorbRate432 η 1
    let w:=rawTopNativePriorTensorWeight432 (N:=N) (M:=N) (k:=4) 1 ρ
    have hw:∀v,1≤w X v:=by
      intro v
      unfold w rawTopNativePriorTensorWeight432
      calc
        (1:ℝ)=∏t:Fin 4,(1:ℝ):=by simp
        _≤_:=Finset.prod_le_prod (fun _ _=>by norm_num) (fun _ _=>Real.one_le_exp (mul_nonneg (by unfold ρ rawTopNativeJetAbsorbRate432;positivity) dist_nonneg))
    have hMass:=(rawTopNativeC4PriorLeadingCoverMass432 (N:=N) (M:=N) 1 (by simp) η hη z.2 z.1.1 z.1.2).1 X
    have hM:(∑v:Fin 4→RawTopNativePhysicalJetSlot432 N.val,|G X v| * w X v)≤C*Real.exp (η*(rawTopActualC4RouteLength432 z.2:ℝ)):=by
      simpa only [G,w,rawTopNativePriorTensorWeight432,C,ρ] using hMass
    have hP:=rawTopNativeSingleRootPointMass432 G w _ X V hw hM
    change |bank z.2 z.1.1 z.1.2*G X V|≤C*a z
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hP (abs_nonneg _)).trans_eq (by unfold a;ring)
  have hStable:∀z,∃b:ℕ,∀n≥b,F n z=F b z:=by
    intro z
    obtain ⟨b,hb⟩:=rawTopNativePriorLeadingC4FixedRootEventually432 x z.2 z.1.1 z.1.2 q
    refine ⟨b,?_⟩
    intro n hn
    exact congrArg (fun u:ℝ=>bank z.2 z.1.1 z.1.2*u) (hb n hn)
  obtain ⟨K,_,_,hK⟩:=rawTopNativeStableCoverSumLimit432 F (fun z=>C*a z) (ha.mul_left C) hDom hStable
  exact hK.cauchySeq

theorem rawTopNativeC3PriorQuarticFixedRootCauchy432(η:ℝ)(hη:0<η)(bank:RawTopDirectC3Bank432)
    (hBank:rawTopActualC3PriorWeighted432 bank η)(x:LiftVector)(q:Fin 4→RawTopNativeLiftedJetSlot432):
    CauchySeq (fun n:ℕ=>let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩;letI:NeZero N.val:=⟨N.ne_zero⟩
      rawTopNativeActualC3PriorQuarticTensor432 (N:=N) bank (rawTopNativePeriodizeLiftSite432 (n:=N.val) x)
        (fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t))):=by
  classical
  let I:=RawTopActualC3Label432×(Fin 2→LiftVector)
  let F:=fun n (a:I)=>let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩;letI:NeZero N.val:=⟨N.ne_zero⟩
    bank a.2 a.1.1 a.1.2*rawTopNativeC3PriorQuarticRootTensor432 N (rawTopNativePeriodizeLiftSite432 (n:=N.val) x)
      a.2 a.1.1 a.1.2 (fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t))
  let C:ℝ:=3*(rawTopNativePriorQuarticUniformLeafCap432 η)^3
  let a:=fun z:I=>|bank z.2 z.1.1 z.1.2| *Real.exp (η*(rawTopActualC3RouteLength432 z.2:ℝ))
  have ha:Summable a:=by
    apply (summable_prod_of_nonneg (fun z:I=>by unfold a;positivity)).mpr
    refine ⟨?_,(hasSum_fintype _).summable⟩
    intro p
    apply Summable.of_nonneg_of_le (fun _=>by unfold a;positivity) _ (hBank p)
    intro z
    unfold a
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith
  have hDom:∀n z,|F n z|≤C*a z:=by
    intro n z
    let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩
    letI:NeZero N.val:=⟨N.ne_zero⟩
    letI:PseudoMetricSpace (NativeSite N.val):=nativeCoarseMetric N.val
    let V:=fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t)
    let X:=rawTopNativePeriodizeLiftSite432 (n:=N.val) x
    let G:=fun x:Site N.val=>rawTopNativeC3PriorQuarticRootTensor432 N x z.2 z.1.1 z.1.2
    let ρ:=rawTopNativeJetAbsorbRate432 η 2
    let w:=rawTopNativePriorQuarticLeafWeight432 (N:=N) (M:=N) 4 1 ρ
    have hw:∀v,1≤w X v:=by
      intro v
      unfold w rawTopNativePriorQuarticLeafWeight432
      calc
        (1:ℝ)=∏t:Fin 4,(1:ℝ):=by simp
        _≤_:=Finset.prod_le_prod (fun _ _=>by norm_num) (fun _ _=>Real.one_le_exp (mul_nonneg (by unfold ρ rawTopNativeJetAbsorbRate432;positivity) dist_nonneg))
    have hMass:=(rawTopNativeC3PriorQuarticCoverMass432 (N:=N) (M:=N) 1 (by simp) η hη z.2 z.1.1 z.1.2).1 X
    have hM:(∑v:Fin 4→RawTopNativePhysicalJetSlot432 N.val,|G X v| * w X v)≤C*Real.exp (η*(rawTopActualC3RouteLength432 z.2:ℝ)):=by
      simpa only [G,w,rawTopNativePriorQuarticLeafWeight432,C,ρ] using hMass
    have hP:=rawTopNativeSingleRootPointMass432 G w _ X V hw hM
    change |bank z.2 z.1.1 z.1.2*G X V|≤C*a z
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hP (abs_nonneg _)).trans_eq (by unfold a;ring)
  have hStable:∀z,∃b:ℕ,∀n≥b,F n z=F b z:=by
    intro z
    obtain ⟨b,hb⟩:=rawTopNativePriorQuarticFixedRootEventually432 x z.2 z.1.1 z.1.2 q
    refine ⟨b,?_⟩
    intro n hn
    exact congrArg (fun u:ℝ=>bank z.2 z.1.1 z.1.2*u) (hb n hn)
  obtain ⟨K,_,_,hK⟩:=rawTopNativeStableCoverSumLimit432 F (fun z=>C*a z) (ha.mul_left C) hDom hStable
  exact hK.cauchySeq

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeC3PriorLeadingFixedRootCauchy432
#print axioms Step17Source.Occupied.Marked.rawTopNativeC4PriorLeadingFixedRootCauchy432
#print axioms Step17Source.Occupied.Marked.rawTopNativeC3PriorQuarticFixedRootCauchy432
