import Step05ActualNativePriorLeadingCoverLimit432

/-! The actual complete inherited leading root coefficient is the
same summed physical tensor (not a separately fitted sequence).
Literal finite root sum commutes with actual old cover only after
absolute summability from the true per-route mass. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Topology Matrix.Norms.L2Operator
open Filter

theorem rawTopNativeActualC3PriorLeadingRootTsumEq432(η:ℝ)(hη:0<η)(bank:RawTopDirectC3Bank432)
    (hBank:rawTopActualC3PriorWeighted432 bank η)(q:Fin 3→RawTopNativeLiftedJetSlot432)(n:ℕ):
    let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩
    letI:NeZero N.val:=⟨N.ne_zero⟩
    (∑x:Site N.val,rawTopNativeActualC3PriorLeadingTensor432 bank x
      (fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t)))=
      ∑'a:RawTopActualC3Label432×(Fin 2→LiftVector),bank a.2 a.1.1 a.1.2*
        rawTopNativePriorLeadingPeriodizedC3Root432 a.2 a.1.1 a.1.2 q n:=by
  classical
  intro N
  letI:NeZero N.val:=⟨N.ne_zero⟩
  let I:=RawTopActualC3Label432×(Fin 2→LiftVector)
  let v:=fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t)
  let C:ℝ:=rawTopNativePriorLeadingUniformLeafCap432 η^3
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
  let F:=fun (x:Site N.val)(z:I)=>bank z.2 z.1.1 z.1.2*
    rawTopNativeC3PriorLeadingRootTensor432 N x z.2 z.1.1 z.1.2 v
  have hAbs(x:Site N.val):Summable (F x):=by
    apply Summable.of_norm_bounded (ha.mul_left C)
    intro z
    rw [Real.norm_eq_abs]
    unfold F C a
    rw [abs_mul]
    have hRoot:|rawTopNativeC3PriorLeadingRootTensor432 N x z.2 z.1.1 z.1.2 v|≤
        rawTopNativePriorLeadingUniformLeafCap432 η^3*Real.exp (η*(rawTopActualC3RouteLength432 z.2:ℝ)):=by
      let ρ:=rawTopNativeJetAbsorbRate432 η 1
      let w:=rawTopNativePriorTensorWeight432 (N:=N) (M:=N) (k:=3) 1 ρ
      have hw(u:Fin 3→RawTopNativePhysicalJetSlot432 N.val):1≤w x u:=
        rawTopNativePriorTensorWeightOne432 1 ρ (by unfold ρ rawTopNativeJetAbsorbRate432;positivity) x u
      refine (le_mul_of_one_le_left (abs_nonneg _) (hw v)).trans ?_
      refine (Finset.single_le_sum (f:=fun u=>w x u* |rawTopNativeC3PriorLeadingRootTensor432 N x z.2 z.1.1 z.1.2 u|)
        (fun u _=>mul_nonneg (by linarith [hw u]) (abs_nonneg _)) (Finset.mem_univ v)).trans ?_
      simpa only [w,rawTopNativePriorTensorWeight432,mul_comm] using
        (rawTopNativeC3PriorLeadingCoverMass432 (N:=N) (M:=N) 1 (by simp) η hη z.2 z.1.1 z.1.2).1 x
    exact (mul_le_mul_of_nonneg_left hRoot (abs_nonneg _)).trans_eq (by ring)
  change (∑x:Site N.val,∑'z:I,F x z)=_
  rw [←Summable.tsum_finsetSum (fun x _=>hAbs x)]
  apply tsum_congr
  intro z
  unfold F rawTopNativePriorLeadingPeriodizedC3Root432
  rw [Finset.mul_sum]

theorem rawTopNativeActualC4PriorLeadingRootTsumEq432(η:ℝ)(hη:0<η)(bank:RawTopDirectC4Bank432)
    (hBank:rawTopActualC4PriorWeighted432 bank η)(q:Fin 4→RawTopNativeLiftedJetSlot432)(n:ℕ):
    let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩
    letI:NeZero N.val:=⟨N.ne_zero⟩
    (∑x:Site N.val,rawTopNativeActualC4PriorLeadingTensor432 bank x
      (fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t)))=
      ∑'a:RawTopActualC4Label432×(Fin 3→LiftVector),bank a.2 a.1.1 a.1.2*
        rawTopNativePriorLeadingPeriodizedC4Root432 a.2 a.1.1 a.1.2 q n:=by
  classical
  intro N
  letI:NeZero N.val:=⟨N.ne_zero⟩
  let I:=RawTopActualC4Label432×(Fin 3→LiftVector)
  let v:=fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t)
  let C:ℝ:=rawTopNativePriorLeadingUniformLeafCap432 η^4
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
  let F:=fun (x:Site N.val)(z:I)=>bank z.2 z.1.1 z.1.2*
    rawTopNativeC4PriorLeadingRootTensor432 N x z.2 z.1.1 z.1.2 v
  have hAbs(x:Site N.val):Summable (F x):=by
    apply Summable.of_norm_bounded (ha.mul_left C)
    intro z
    rw [Real.norm_eq_abs]
    unfold F C a
    rw [abs_mul]
    have hRoot:|rawTopNativeC4PriorLeadingRootTensor432 N x z.2 z.1.1 z.1.2 v|≤
        rawTopNativePriorLeadingUniformLeafCap432 η^4*Real.exp (η*(rawTopActualC4RouteLength432 z.2:ℝ)):=by
      let ρ:=rawTopNativeJetAbsorbRate432 η 1
      let w:=rawTopNativePriorTensorWeight432 (N:=N) (M:=N) (k:=4) 1 ρ
      have hw(u:Fin 4→RawTopNativePhysicalJetSlot432 N.val):1≤w x u:=
        rawTopNativePriorTensorWeightOne432 1 ρ (by unfold ρ rawTopNativeJetAbsorbRate432;positivity) x u
      refine (le_mul_of_one_le_left (abs_nonneg _) (hw v)).trans ?_
      refine (Finset.single_le_sum (f:=fun u=>w x u* |rawTopNativeC4PriorLeadingRootTensor432 N x z.2 z.1.1 z.1.2 u|)
        (fun u _=>mul_nonneg (by linarith [hw u]) (abs_nonneg _)) (Finset.mem_univ v)).trans ?_
      simpa only [w,rawTopNativePriorTensorWeight432,mul_comm] using
        (rawTopNativeC4PriorLeadingCoverMass432 (N:=N) (M:=N) 1 (by simp) η hη z.2 z.1.1 z.1.2).1 x
    exact (mul_le_mul_of_nonneg_left hRoot (abs_nonneg _)).trans_eq (by ring)
  change (∑x:Site N.val,∑'z:I,F x z)=_
  rw [←Summable.tsum_finsetSum (fun x _=>hAbs x)]
  apply tsum_congr
  intro z
  unfold F rawTopNativePriorLeadingPeriodizedC4Root432
  rw [Finset.mul_sum]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualC3PriorLeadingRootTsumEq432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualC4PriorLeadingRootTsumEq432
