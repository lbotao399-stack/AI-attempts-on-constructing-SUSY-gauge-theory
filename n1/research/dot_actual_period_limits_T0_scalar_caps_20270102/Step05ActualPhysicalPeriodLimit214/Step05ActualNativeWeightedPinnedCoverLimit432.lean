import Step05ActualNativeLiftedRelativeDistance432
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Step05ActualNativeCrossPeriodCovPolarEventually432

/-! Actual infinite-cover coefficient mass from true finite pinned
ordinary torus arrays. Each finite set of lifted relative labels fits
one sufficiently large actual period without alias. The physical sup
metric pays the Laurent L1 weight with factor four. Only the two
needed analytic inputs (physical finite ℓ1 and pointwise convergence)
remain explicit, not a summability callback. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Topology
open Filter
def rawTopNativeLiftedRelativeLength432{k:ℕ}(z:Fin k→RawTopNativeLiftedJetSlot432):ℝ:=
  ∑t:Fin k,∑a:Fin 4,((z t).1.1 a).natAbs

def rawTopNativePeriodizedNumberedLabels432(k n:ℕ)[NeZero n]
    (z:Fin k→RawTopNativeLiftedJetSlot432):Fin k→RawTopNativePhysicalJetSlot432 n:=
  fun t=>rawTopNativePeriodizeLiftJet432 (n:=n) (z t)

def rawTopNativePhysicalRelativeWeight432{k n:ℕ}[NeZero n](ρ:ℝ)
    (z:Fin k→RawTopNativePhysicalJetSlot432 n):ℝ:=
  letI : PseudoMetricSpace (NativeSite n):=nativeCoarseMetric n
  ∏t:Fin k,Real.exp (ρ*dist (toNativeSite (rawTopNativePeriodizeLiftSite432 (n:=n) 0)) (toNativeSite (z t).1.1))

theorem rawTopNativeLiftedRelativeWeightLe432{k n:ℕ}[NeZero n](P:ℕ)(hn:2*P<n)
    (ρ:ℝ)(hρ:0≤ρ)(z:Fin k→RawTopNativeLiftedJetSlot432)(hz:∀t a,|(z t).1.1 a|≤(P:ℤ)):
    Real.exp (ρ/4*rawTopNativeLiftedRelativeLength432 z)≤
      rawTopNativePhysicalRelativeWeight432 ρ (rawTopNativePeriodizedNumberedLabels432 k n z):=by
  letI : PseudoMetricSpace (NativeSite n):=nativeCoarseMetric n
  unfold rawTopNativeLiftedRelativeLength432 rawTopNativePhysicalRelativeWeight432
  rw [←Real.exp_sum,Finset.mul_sum]
  apply Real.exp_le_exp.mpr
  apply Finset.sum_le_sum
  intro t _
  have h:=rawTopNativeLiftedRelativeDistance432 (n:=n) P hn (z t).1.1 (hz t)
  change ρ/4*(∑a:Fin 4,((z t).1.1 a).natAbs:ℝ)≤ρ*dist
    (toNativeSite (rawTopNativePeriodizeLiftSite432 (n:=n) 0))
    (toNativeSite (rawTopNativePeriodizeLiftSite432 (n:=n) (z t).1.1))
  nlinarith [mul_le_mul_of_nonneg_left h (show 0≤ρ/4 by positivity)]

theorem rawTopNativeWeightedPinnedCoverLimit432{k:ℕ}(ρ C:ℝ)(hρ:0<ρ)
    (F:∀n:ℕ,(Fin k→RawTopNativePhysicalJetSlot432 (n+1))→ℝ)
    (K:(Fin k→RawTopNativeLiftedJetSlot432)→ℝ)
    (hF:∀n:ℕ,letI : NeZero (n+1):=⟨Nat.succ_ne_zero _⟩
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
      filter_upwards [eventually_ge_atTop (2*P)] with n hn0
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
        _≤_:= (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun q _ _=>by unfold rawTopNativePhysicalRelativeWeight432;positivity)).trans (hF n)
    have ht:Tendsto f atTop (𝓝 (∑z∈s,g z)):=by
      unfold f g
      apply tendsto_finset_sum
      intro z hz
      exact tendsto_const_nhds.mul ((hLim z).abs)
    exact le_of_tendsto ht hPrice
  exact ⟨summable_of_sum_le hg hSum,Real.tsum_le_of_sum_le hg hSum⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeLiftedRelativeWeightLe432
#print axioms Step17Source.Occupied.Marked.rawTopNativeWeightedPinnedCoverLimit432
