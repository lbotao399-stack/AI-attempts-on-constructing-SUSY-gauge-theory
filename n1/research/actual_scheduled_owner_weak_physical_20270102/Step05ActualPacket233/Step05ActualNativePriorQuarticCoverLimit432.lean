import Step05ActualNativePriorQuarticPeriodizedRoot432
import Step05ActualNativePriorQuarticCoverSum432
import Step05ActualNativePriorLeadingCoverLimit432

/-! Same actual inherited C3 quartic root tensor and old C3 weighted
bank. The three placements of the new degree-two occurrence stabilize
and the actual pinned mass dominates every original cover label.
Tannery produces the actual inherited quartic cover limit. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Topology
open Filter

theorem rawTopNativePriorQuarticPeriodizedRootPrice432(η:ℝ)(hη:0<η)(z:Fin 2→LiftVector)
    (f:Fin 3→HistTwo)(c:Fin 3→Fin 3)(q:Fin 4→RawTopNativeLiftedJetSlot432)(n:ℕ):
    |rawTopNativePriorQuarticPeriodizedRoot432 z f c q n|≤
      3*(rawTopNativePriorQuarticUniformLeafCap432 η)^3*Real.exp (η*(rawTopActualC3RouteLength432 z:ℝ)):=by
  classical
  let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩
  letI : NeZero N.val:=⟨N.ne_zero⟩
  let F:=fun x:Site N.val=>rawTopNativeC3PriorQuarticRootTensor432 N x z f c
  let ρ:=rawTopNativeJetAbsorbRate432 η 2
  let w:=rawTopNativePriorTensorWeight432 (N:=N) (M:=N) (k:=4) 1 ρ
  let v:=fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t)
  have hw:∀x u,1≤w x u:=fun x u=>rawTopNativePriorTensorWeightOne432 1 ρ (by unfold ρ rawTopNativeJetAbsorbRate432;positivity) x u
  have hMass:=(rawTopNativeC3PriorQuarticCoverMass432 (N:=N) (M:=N) 1 (by simp) η hη z f c).2 (0:Fin 4) (v 0)
  have hM:(∑x:Site N.val,∑u:Fin 4→RawTopNativePhysicalJetSlot432 N.val,if u 0=v 0 then w x u* |F x u| else 0)≤
      3*(rawTopNativePriorQuarticUniformLeafCap432 η)^3*Real.exp (η*(rawTopActualC3RouteLength432 z:ℝ)):=by
    simpa only [F,w,rawTopNativePriorTensorWeight432,rawTopNativePriorQuarticLeafWeight432,mul_comm] using hMass
  exact rawTopNativePinnedRootPointMass432 F w _ v 0 hw hM

theorem rawTopNativeActualC3PriorQuarticCoverLimit432(η:ℝ)(hη:0<η)(bank:RawTopDirectC3Bank432)
    (hBank:rawTopActualC3PriorWeighted432 bank η)(q:Fin 4→RawTopNativeLiftedJetSlot432):
    let I:=RawTopActualC3Label432×(Fin 2→LiftVector)
    let F:=fun n (a:I)=>bank a.2 a.1.1 a.1.2*rawTopNativePriorQuarticPeriodizedRoot432 a.2 a.1.1 a.1.2 q n
    ∃K:I→ℝ,Summable (fun z=>|K z|)∧(∀z,∀ᶠ n in atTop,F n z=K z)∧
      Tendsto (fun n=>∑'z,F n z) atTop (𝓝 (∑'z,K z)):=by
  intro I F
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
  apply rawTopNativeStableCoverSumLimit432 F (fun z=>C*a z) (ha.mul_left C)
  · intro n z
    unfold F C a
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (rawTopNativePriorQuarticPeriodizedRootPrice432 η hη z.2 z.1.1 z.1.2 q n) (abs_nonneg _)).trans_eq (by ring)
  · intro z
    obtain ⟨b,hb⟩:=rawTopNativePriorQuarticPeriodizedRootEventually432 z.2 z.1.1 z.1.2 q
    refine ⟨b,?_⟩
    intro n hn;unfold F;rw [hb n hn]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorQuarticPeriodizedRootPrice432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualC3PriorQuarticCoverLimit432
