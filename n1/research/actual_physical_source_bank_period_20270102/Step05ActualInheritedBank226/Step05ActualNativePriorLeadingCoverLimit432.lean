import Step05ActualNativePriorLeadingPeriodizedPrice432
import Mathlib.Analysis.Normed.Group.Tannery

/-! Actual inherited leading C3/C4 complete cover root coefficient
limit, with the same old weighted bank and true finite-word root
stabilization. No arbitrary limUnder or independent candidate bank. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Topology
open Filter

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

theorem rawTopNativeActualC3PriorLeadingCoverLimit432(η:ℝ)(hη:0<η)(bank:RawTopDirectC3Bank432)
    (hBank:rawTopActualC3PriorWeighted432 bank η)(q:Fin 3→RawTopNativeLiftedJetSlot432):
    let I:=RawTopActualC3Label432×(Fin 2→LiftVector)
    let F:=fun n (a:I)=>bank a.2 a.1.1 a.1.2*rawTopNativePriorLeadingPeriodizedC3Root432 a.2 a.1.1 a.1.2 q n
    ∃K:I→ℝ,Summable (fun z=>|K z|)∧(∀z,∀ᶠ n in atTop,F n z=K z)∧
      Tendsto (fun n=>∑'z,F n z) atTop (𝓝 (∑'z,K z)):=by
  intro I F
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
  apply rawTopNativeStableCoverSumLimit432 F (fun z=>C*a z) (ha.mul_left C)
  · intro n z
    unfold F C a
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (rawTopNativePriorLeadingPeriodizedC3RootPrice432 η hη z.2 z.1.1 z.1.2 q n) (abs_nonneg _)).trans_eq (by ring)
  · intro z
    obtain ⟨b,hb⟩:=rawTopNativePriorLeadingPeriodizedC3RootEventually432 z.2 z.1.1 z.1.2 q
    refine ⟨b,?_⟩
    intro n hn;unfold F;rw [hb n hn]

theorem rawTopNativeActualC4PriorLeadingCoverLimit432(η:ℝ)(hη:0<η)(bank:RawTopDirectC4Bank432)
    (hBank:rawTopActualC4PriorWeighted432 bank η)(q:Fin 4→RawTopNativeLiftedJetSlot432):
    let I:=RawTopActualC4Label432×(Fin 3→LiftVector)
    let F:=fun n (a:I)=>bank a.2 a.1.1 a.1.2*rawTopNativePriorLeadingPeriodizedC4Root432 a.2 a.1.1 a.1.2 q n
    ∃K:I→ℝ,Summable (fun z=>|K z|)∧(∀z,∀ᶠ n in atTop,F n z=K z)∧
      Tendsto (fun n=>∑'z,F n z) atTop (𝓝 (∑'z,K z)):=by
  intro I F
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
  apply rawTopNativeStableCoverSumLimit432 F (fun z=>C*a z) (ha.mul_left C)
  · intro n z
    unfold F C a
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (rawTopNativePriorLeadingPeriodizedC4RootPrice432 η hη z.2 z.1.1 z.1.2 q n) (abs_nonneg _)).trans_eq (by ring)
  · intro z
    obtain ⟨b,hb⟩:=rawTopNativePriorLeadingPeriodizedC4RootEventually432 z.2 z.1.1 z.1.2 q
    refine ⟨b,?_⟩
    intro n hn;unfold F;rw [hb n hn]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualC3PriorLeadingCoverLimit432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualC4PriorLeadingCoverLimit432
