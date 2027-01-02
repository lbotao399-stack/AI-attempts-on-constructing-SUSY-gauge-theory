import Step05ActualNativePriorLeadingWordCore432

noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Topology
open Filter
set_option maxHeartbeats 3000000
theorem rawTopNativeStableCoverSumLimit432{I:Type}(F:ℕ→I→ℝ)(g:I→ℝ)
    (hG:Summable g)(hDom:∀n z,|F n z|≤g z)
    (hStable:∀z,∃b:ℕ,∀n≥b,F n z=F b z):
    ∃K:I→ℝ,Summable (fun z=>|K z|)∧(∀z,∀ᶠ n in atTop,F n z=K z)∧
      Tendsto (fun n=>∑'z,F n z) atTop (𝓝 (∑'z,K z)):=by
  classical
  let b:=fun z=>Classical.choose (hStable z)
  let K:=fun z=>F (b z) z
  have hK:Summable (fun z=>|K z|):=Summable.of_nonneg_of_le (fun _=>abs_nonneg _) (fun z=>hDom (b z) z) hG
  have hev(z:I):∀ᶠ n in atTop,F n z=K z:=by
    filter_upwards [eventually_ge_atTop (b z)] with n hn
    exact Classical.choose_spec (hStable z) n hn
  refine ⟨K,hK,hev,?_⟩
  apply tendsto_tsum_of_dominated_convergence (G:=ℝ) (f:=F) (g:=K) hG
  · intro z;exact Tendsto.congr' ((hev z).mono (fun _ hn=>hn.symm)) tendsto_const_nhds
  · exact Eventually.of_forall (fun n z=>by simpa [Real.norm_eq_abs] using hDom n z)


theorem rawTopNativeC3PriorLeadingFixedRootCauchy432(η:ℝ)(hη:0<η)(bank:RawTopDirectC3Bank432)
    (hBank:rawTopActualC3PriorWeighted432 bank η)(x:LiftVector)(q:Fin 3→RawTopNativeLiftedJetSlot432):
    CauchySeq (fun n:ℕ=>let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩;letI:NeZero N.val:=⟨N.ne_zero⟩
      rawTopNativeActualC3PriorLeadingTensor432 N bank (rawTopNativePeriodizeLiftSite432 (n:=N.val) x)
        (fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t))):=by
  classical
  let I:=RawTopActualC3Label432×(Fin 2→LiftVector)
  let F:=fun n (a:I)=>let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩;letI:NeZero N.val:=⟨N.ne_zero⟩
    bank a.2 a.1.1 a.1.2*rawTopNativeC3PriorLeadingRootTensor432 N (rawTopNativePeriodizeLiftSite432 (n:=N.val) x)
      a.2 a.1.1 a.1.2 (fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t))
  let a:=fun z:I=>|bank z.2 z.1.1 z.1.2|
  have ha:Summable a:=by
    apply (summable_prod_of_nonneg (fun z:I=>by unfold a;positivity)).mpr
    refine ⟨?_,(hasSum_fintype _).summable⟩
    intro p
    apply Summable.of_nonneg_of_le (fun _=>by unfold a;positivity) _ (hBank p)
    intro z
    unfold a
    apply le_mul_of_one_le_right (abs_nonneg _)
    exact Real.one_le_exp (mul_nonneg hη.le (by positivity))
  have hDom:∀n z,|F n z|≤(4:ℝ)^3*a z:=by
    intro n z
    let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩
    letI:NeZero N.val:=⟨N.ne_zero⟩
    change |bank z.2 z.1.1 z.1.2 * rawTopNativeC3PriorLeadingRootTensor432 N
       (rawTopNativePeriodizeLiftSite432 (n:=N.val) x) z.2 z.1.1 z.1.2
       (fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t))|≤_
    rw [abs_mul,rawTopNativeC3PriorLeadingRootTensor432,Finset.abs_prod]
    have hp:(∏i:Fin 3,|rawTopNativePriorLeadingLeafTensor432 N
        (rawTopNativePeriodizeLiftSite432 (n:=N.val) x) (rawTopDirectC3Route432 z.2 i)
        (orderedFaceAxis (z.1.1 i) 0) (orderedFaceAxis (z.1.1 i) 1) (z.1.2 i)
        (rawTopNativePeriodizeLiftJet432 (n:=N.val) (q i))|)≤∏i:Fin 3,(4:ℝ):=
      Finset.prod_le_prod (fun _ _=>abs_nonneg _) (fun i _=>rawTopNativePriorLeadingLeafDirectBound432 N _ _ _ _ _ _)
    calc
      _≤|bank z.2 z.1.1 z.1.2| *(∏i:Fin 3,(4:ℝ)):=mul_le_mul_of_nonneg_left hp (abs_nonneg _)
      _=(4:ℝ)^3*a z:=by unfold a; simp;ring
  have hStable:∀z,∃b:ℕ,∀n≥b,F n z=F b z:=by
    intro z
    obtain ⟨b,hb⟩:=rawTopNativePriorLeadingFixedRootEventually432 x z.2 z.1.1 z.1.2 q
    refine ⟨b,?_⟩
    intro n hn
    exact congrArg (fun u:ℝ=>bank z.2 z.1.1 z.1.2*u) (hb n hn)
  obtain ⟨K,_,_,hK⟩:=rawTopNativeStableCoverSumLimit432 F (fun z=>(4:ℝ)^3*a z) (ha.mul_left _) hDom hStable
  exact hK.cauchySeq

theorem rawTopNativeC4PriorLeadingFixedRootCauchy432(η:ℝ)(hη:0<η)(bank:RawTopDirectC4Bank432)
    (hBank:rawTopActualC4PriorWeighted432 bank η)(x:LiftVector)(q:Fin 4→RawTopNativeLiftedJetSlot432):
    CauchySeq (fun n:ℕ=>let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩;letI:NeZero N.val:=⟨N.ne_zero⟩
      rawTopNativeActualC4PriorLeadingTensor432 N bank (rawTopNativePeriodizeLiftSite432 (n:=N.val) x)
        (fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t))):=by
  classical
  let I:=RawTopActualC4Label432×(Fin 3→LiftVector)
  let F:=fun n (a:I)=>let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩;letI:NeZero N.val:=⟨N.ne_zero⟩
    bank a.2 a.1.1 a.1.2*rawTopNativeC4PriorLeadingRootTensor432 N (rawTopNativePeriodizeLiftSite432 (n:=N.val) x)
      a.2 a.1.1 a.1.2 (fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t))
  let a:=fun z:I=>|bank z.2 z.1.1 z.1.2|
  have ha:Summable a:=by
    apply (summable_prod_of_nonneg (fun z:I=>by unfold a;positivity)).mpr
    refine ⟨?_,(hasSum_fintype _).summable⟩
    intro p
    apply Summable.of_nonneg_of_le (fun _=>by unfold a;positivity) _ (hBank p)
    intro z
    unfold a
    apply le_mul_of_one_le_right (abs_nonneg _)
    exact Real.one_le_exp (mul_nonneg hη.le (by positivity))
  have hDom:∀n z,|F n z|≤(4:ℝ)^4*a z:=by
    intro n z
    let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩
    letI:NeZero N.val:=⟨N.ne_zero⟩
    change |bank z.2 z.1.1 z.1.2 * rawTopNativeC4PriorLeadingRootTensor432 N
       (rawTopNativePeriodizeLiftSite432 (n:=N.val) x) z.2 z.1.1 z.1.2
       (fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t))|≤_
    rw [abs_mul,rawTopNativeC4PriorLeadingRootTensor432,Finset.abs_prod]
    have hp:(∏i:Fin 4,|rawTopNativePriorLeadingLeafTensor432 N
        (rawTopNativePeriodizeLiftSite432 (n:=N.val) x) (rawTopDirectC4Route432 z.2 i)
        (orderedFaceAxis (z.1.1 i) 0) (orderedFaceAxis (z.1.1 i) 1) (z.1.2 i)
        (rawTopNativePeriodizeLiftJet432 (n:=N.val) (q i))|)≤∏i:Fin 4,(4:ℝ):=
      Finset.prod_le_prod (fun _ _=>abs_nonneg _) (fun i _=>rawTopNativePriorLeadingLeafDirectBound432 N _ _ _ _ _ _)
    calc
      _≤|bank z.2 z.1.1 z.1.2| *(∏i:Fin 4,(4:ℝ)):=mul_le_mul_of_nonneg_left hp (abs_nonneg _)
      _=(4:ℝ)^4*a z:=by unfold a; simp;ring
  have hStable:∀z,∃b:ℕ,∀n≥b,F n z=F b z:=by
    intro z
    obtain ⟨b,hb⟩:=rawTopNativePriorLeadingC4FixedRootEventually432 x z.2 z.1.1 z.1.2 q
    refine ⟨b,?_⟩
    intro n hn
    exact congrArg (fun u:ℝ=>bank z.2 z.1.1 z.1.2*u) (hb n hn)
  obtain ⟨K,_,_,hK⟩:=rawTopNativeStableCoverSumLimit432 F (fun z=>(4:ℝ)^4*a z) (ha.mul_left _) hDom hStable
  exact hK.cauchySeq

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeC3PriorLeadingFixedRootCauchy432
#print axioms Step17Source.Occupied.Marked.rawTopNativeC4PriorLeadingFixedRootCauchy432
