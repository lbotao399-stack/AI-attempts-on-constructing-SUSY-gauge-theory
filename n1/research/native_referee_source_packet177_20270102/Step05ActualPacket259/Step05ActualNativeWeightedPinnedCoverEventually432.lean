import Step05ActualNativeWeightedPinnedCoverLimit432

/-! Genuine expanding periods need the same pinned bound only after
actual patch registration becomes valid. All finite relative label
sets eventually fit; preserve exactly the original absolute limit. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Topology
open Filter
theorem rawTopNativeWeightedPinnedCoverEventually432{k:ℕ}(ρ C:ℝ)(hρ:0<ρ)
    (F:∀n:ℕ,(Fin k→RawTopNativePhysicalJetSlot432 (n+1))→ℝ)
    (K:(Fin k→RawTopNativeLiftedJetSlot432)→ℝ)
    (hF:∀ᶠ n:ℕ in atTop,letI : NeZero (n+1):=⟨Nat.succ_ne_zero _⟩
      ∑q:Fin k→RawTopNativePhysicalJetSlot432 (n+1),rawTopNativePhysicalRelativeWeight432 ρ q*|F n q|≤C)
    (hLim:∀z, Tendsto (fun n:ℕ=>letI : NeZero (n+1):=⟨Nat.succ_ne_zero _⟩
      F n (rawTopNativePeriodizedNumberedLabels432 k (n+1) z)) atTop (𝓝 (K z))):
    Summable (fun z=>Real.exp (ρ/4*rawTopNativeLiftedRelativeLength432 z)*|K z|) ∧
    (∑'z,Real.exp (ρ/4*rawTopNativeLiftedRelativeLength432 z)*|K z|)≤C:=by
  classical
  let g:=fun z=>Real.exp (ρ/4*rawTopNativeLiftedRelativeLength432 z)*|K z|
  have hg:0≤g:=fun z=>by unfold g;positivity
  have hSum(s:Finset (Fin k→RawTopNativeLiftedJetSlot432)):∑z∈s,g z≤C:=by
    let D:=s.toList.flatMap (fun z=>(List.ofFn z).map (fun t=>t.1.1))
    obtain ⟨P,hP⟩:=rawTopNativeLiftedCoordinateListBound432 D
    have hAll(z)(hz:z∈s)(t:Fin k)(a:Fin 4):|(z t).1.1 a|≤(P:ℤ):=by
      apply hP (z t).1.1
      simp only [D,List.mem_flatMap,Finset.mem_toList,List.mem_map,List.mem_ofFn]
      exact ⟨z,hz,z t,⟨t,rfl⟩,rfl⟩
    let f:=fun n:ℕ=>letI : NeZero (n+1):=⟨Nat.succ_ne_zero _⟩
      ∑z∈s,Real.exp (ρ/4*rawTopNativeLiftedRelativeLength432 z)*|F n (rawTopNativePeriodizedNumberedLabels432 k (n+1) z)|
    have hPrice:∀ᶠ n in atTop,f n≤C:=by
      filter_upwards [eventually_ge_atTop (2*P),hF] with n hn0 hFn
      letI : NeZero (n+1):=⟨Nat.succ_ne_zero _⟩
      have hn:2*P<n+1:=by omega
      let φ:=rawTopNativePeriodizedNumberedLabels432 k (n+1)
      have hInj:∀x∈s,∀y∈s,φ x=φ y→x=y:=by
        intro x hx y hy h
        funext t
        exact (rawTopNativeLiftJetNoAlias432 P hn (x t) (y t) (hAll x hx t) (hAll y hy t)).mp (congrFun h t)
      calc
        f n ≤∑z∈s,rawTopNativePhysicalRelativeWeight432 ρ (φ z)*|F n (φ z)|:=by
          unfold f
          apply Finset.sum_le_sum
          intro z hz
          exact mul_le_mul_of_nonneg_right (rawTopNativeLiftedRelativeWeightLe432 P hn ρ hρ.le z (hAll z hz)) (abs_nonneg _)
        _=∑q∈s.image φ,rawTopNativePhysicalRelativeWeight432 ρ q*|F n q|:= by rw [Finset.sum_image hInj]
        _≤_:= (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun q _ _=>by unfold rawTopNativePhysicalRelativeWeight432;positivity)).trans hFn
    have ht:Tendsto f atTop (𝓝 (∑z∈s,g z)):=by
      unfold f g
      apply tendsto_finset_sum
      intro z hz
      exact tendsto_const_nhds.mul ((hLim z).abs)
    exact le_of_tendsto ht hPrice
  exact ⟨summable_of_sum_le hg hSum,Real.tsum_le_of_sum_le hg hSum⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeWeightedPinnedCoverEventually432
