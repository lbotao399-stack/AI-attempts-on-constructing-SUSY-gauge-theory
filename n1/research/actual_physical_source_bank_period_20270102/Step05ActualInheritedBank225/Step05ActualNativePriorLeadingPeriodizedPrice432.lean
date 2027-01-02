import Step05ActualNativePriorLeadingPeriodizedRoot432
import Step05ActualNativePriorLeadingCoverSum432

/-! Actual pointwise physical rooted product price before period: the
true pinned complete mass bounds each fixed numbered tuple. This
supplies a genuine dominating original prior cover term. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators

theorem rawTopNativePinnedRootPointMass432{X S:Type}[Fintype X][Fintype S][DecidableEq S]{k:ℕ}
    (F:X→(Fin k→S)→ℝ)(w:X→(Fin k→S)→ℝ)(B:ℝ)(q:Fin k→S)(s:Fin k)
    (hw:∀x u,1≤w x u)(hMass:(∑x:X,∑u:Fin k→S,if u s=q s then w x u*|F x u| else 0)≤B):
    |∑x:X,F x q|≤B:=by
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  refine (Finset.sum_le_sum (fun x _=>?_)).trans hMass
  refine (le_mul_of_one_le_left (abs_nonneg _) (hw x q)).trans ?_
  have h:=Finset.single_le_sum (f:=fun u:Fin k→S=>if u s=q s then w x u*|F x u| else 0)
    (fun u _=>by
      split
      · exact mul_nonneg (by linarith [hw x u]) (abs_nonneg _)
      · norm_num) (Finset.mem_univ q)
  simpa using h

theorem rawTopNativePriorLeadingPeriodizedC3RootPrice432(η:ℝ)(hη:0<η)(z:Fin 2→LiftVector)
    (f:Fin 3→HistTwo)(c:Fin 3→Fin 3)(q:Fin 3→RawTopNativeLiftedJetSlot432)(n:ℕ):
    |rawTopNativePriorLeadingPeriodizedC3Root432 z f c q n|≤
      (rawTopNativePriorLeadingUniformLeafCap432 η)^3*Real.exp (η*(rawTopActualC3RouteLength432 z:ℝ)):=by
  classical
  let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩
  letI : NeZero N.val:=⟨N.ne_zero⟩
  let F:=fun x:Site N.val=>rawTopNativeC3PriorLeadingRootTensor432 N x z f c
  let ρ:=rawTopNativeJetAbsorbRate432 η 1
  let w:=rawTopNativePriorTensorWeight432 (N:=N) (M:=N) (k:=3) 1 ρ
  let v:=fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t)
  have hw:∀x u,1≤w x u:=fun x u=>rawTopNativePriorTensorWeightOne432 1 ρ (by unfold ρ rawTopNativeJetAbsorbRate432;positivity) x u
  have hMass:=(rawTopNativeC3PriorLeadingCoverMass432 (N:=N) (M:=N) 1 (by simp) η hη z f c).2 (0:Fin 3) (v 0)
  have hM:(∑x:Site N.val,∑u:Fin 3→RawTopNativePhysicalJetSlot432 N.val,if u 0=v 0 then w x u*|F x u| else 0)≤
      (rawTopNativePriorLeadingUniformLeafCap432 η)^3*Real.exp (η*(rawTopActualC3RouteLength432 z:ℝ)):=by
    simpa only [F,w,rawTopNativePriorTensorWeight432,mul_comm] using hMass
  exact rawTopNativePinnedRootPointMass432 F w _ v 0 hw hM

theorem rawTopNativePriorLeadingPeriodizedC4RootPrice432(η:ℝ)(hη:0<η)(z:Fin 3→LiftVector)
    (f:Fin 4→HistTwo)(c:Fin 4→Fin 3)(q:Fin 4→RawTopNativeLiftedJetSlot432)(n:ℕ):
    |rawTopNativePriorLeadingPeriodizedC4Root432 z f c q n|≤
      (rawTopNativePriorLeadingUniformLeafCap432 η)^4*Real.exp (η*(rawTopActualC4RouteLength432 z:ℝ)):=by
  classical
  let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩
  letI : NeZero N.val:=⟨N.ne_zero⟩
  let F:=fun x:Site N.val=>rawTopNativeC4PriorLeadingRootTensor432 N x z f c
  let ρ:=rawTopNativeJetAbsorbRate432 η 1
  let w:=rawTopNativePriorTensorWeight432 (N:=N) (M:=N) (k:=4) 1 ρ
  let v:=fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t)
  have hw:∀x u,1≤w x u:=fun x u=>rawTopNativePriorTensorWeightOne432 1 ρ (by unfold ρ rawTopNativeJetAbsorbRate432;positivity) x u
  have hMass:=(rawTopNativeC4PriorLeadingCoverMass432 (N:=N) (M:=N) 1 (by simp) η hη z f c).2 (0:Fin 4) (v 0)
  have hM:(∑x:Site N.val,∑u:Fin 4→RawTopNativePhysicalJetSlot432 N.val,if u 0=v 0 then w x u*|F x u| else 0)≤
      (rawTopNativePriorLeadingUniformLeafCap432 η)^4*Real.exp (η*(rawTopActualC4RouteLength432 z:ℝ)):=by
    simpa only [F,w,rawTopNativePriorTensorWeight432,mul_comm] using hMass
  exact rawTopNativePinnedRootPointMass432 F w _ v 0 hw hM

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorLeadingPeriodizedC3RootPrice432
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorLeadingPeriodizedC4RootPrice432
