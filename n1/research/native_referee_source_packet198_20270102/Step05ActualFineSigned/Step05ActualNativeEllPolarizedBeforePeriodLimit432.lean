import Step05ActualNativeCrossPeriodCovPolarEventually432
import Step05ActualNativeCovPolarBeforePeriodPoint432
import Step05ActualNativeEllPolarizedLiteral432
import Mathlib.Analysis.Normed.Group.Tannery

/-! Actual original old ell row coefficient has a genuine limit under
fixed lifted numbered slots. Every fixed integer-cover word stabilizes
exactly before summing, and the actual old before-L exponential ell
mass dominates the entire physical cover. The limit is a true cover
sum; not an arbitrary limUnder definition or fitted periodic bank. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Filter

def rawTopNativePeriodizedEllCover432{k:ℕ}(steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (a:HistTwo)(c:Fin 3)(x:LiftVector)(q:Fin k→RawTopNativeLiftedJetSlot432)(n:ℕ)(z:HistTwo×LiftVector):ℝ:=
  letI : NeZero (n+1):=⟨Nat.succ_ne_zero n⟩
  rawTopNativeEllPolarizedCover432 steps row a c (rawTopNativePeriodizeLiftSite432 (n:=n+1) x)
    (fun t=>rawTopNativePeriodizeLiftJet432 (n:=n+1) (q t)) z

theorem rawTopNativePeriodizedEllCoverEventually432{k:ℕ}(steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (a:HistTwo)(c:Fin 3)(x:LiftVector)(q:Fin k→RawTopNativeLiftedJetSlot432)(z:HistTwo×LiftVector):
    ∃b:ℕ,∀n≥b,rawTopNativePeriodizedEllCover432 steps row a c x q n z=
      rawTopNativePeriodizedEllCover432 steps row a c x q b z:=by
  obtain ⟨P,hP⟩:=rawTopNativeCrossPeriodCovPolarEventually432 q x (canonicalRoute z.2)
    (orderedFaceAxis z.1 0) (orderedFaceAxis z.1 1) c
  refine ⟨2*P,?_⟩
  intro n hn
  letI : NeZero (n+1):=⟨Nat.succ_ne_zero n⟩
  letI : NeZero (2*P+1):=⟨Nat.succ_ne_zero (2*P)⟩
  have h:=hP (n+1) (2*P+1) (by omega) (by omega)
  unfold rawTopNativePeriodizedEllCover432 rawTopNativeEllPolarizedCover432
  rw [h]

theorem rawTopNativePeriodizedEllCoverLimit432{k:ℕ}
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (a:HistTwo)(c:Fin 3)(x:LiftVector)(q:Fin k→RawTopNativeLiftedJetSlot432):
    ∃K:HistTwo×LiftVector→ℝ,Summable (fun z=>|K z|)∧
      (∀z,∀ᶠ n in atTop,rawTopNativePeriodizedEllCover432 steps row a c x q n z=K z)∧
      Tendsto (fun n=>∑'z,rawTopNativePeriodizedEllCover432 steps row a c x q n z) atTop (𝓝 (∑'z,K z)):=by
  classical
  let η:=actualOldHistUniformContourWidth432 J κmin row/4
  let BP:=rawTopNativeJetTensorCap432 k c*rawTopNativeJetPolyCap432 k η*Real.exp (2*η)
  let C:=fun z:HistTwo×LiftVector=>rawTopOriginalEllCoeff432 steps row z.2 a z.1
  let A:=fun z:HistTwo×LiftVector=>Real.exp (η*(actualOrdinaryEllCoverLength432 z.2:ℝ))*|C z|
  let f:=rawTopNativePeriodizedEllCover432 steps row a c x q
  have hη:0<η:=(actualOldUniformEllWeightedCover432 J steps hA hJ κmin hmin hκ row hRow a a).1
  have hBP:0≤BP:=by unfold BP rawTopNativeJetTensorCap432 rawTopNativeJetPolyCap432 rawTopNativePhysicalJetColorCap432;positivity
  have hAs(p:HistTwo):Summable (fun z:LiftVector=>A (p,z)):=by
    simpa [A,C,η,rawTopOriginalLiteralEllCoeffEq432] using
      (actualOldUniformEllWeightedCover432 J steps hA hJ κmin hmin hκ row hRow a p).2.1
  have hA0(z:HistTwo×LiftVector):0≤A z:=by unfold A;positivity
  have hSum:Summable A:=(summable_prod_of_nonneg hA0).mpr ⟨hAs,(hasSum_fintype _).summable⟩
  have hdom(n:ℕ)(z:HistTwo×LiftVector):|f n z|≤BP*A z:=by
    letI : NeZero (n+1):=⟨Nat.succ_ne_zero n⟩
    unfold f rawTopNativePeriodizedEllCover432 rawTopNativeEllPolarizedCover432
    rw [abs_mul]
    have h:=rawTopNativeCovPolarBeforePeriodPoint432 (k:=k) η hη (rawTopNativePeriodizeLiftSite432 (n:=n+1) x)
      (canonicalRoute z.2) (orderedFaceAxis z.1 0) (orderedFaceAxis z.1 1) c
      (fun t=>rawTopNativePeriodizeLiftJet432 (n:=n+1) (q t))
    have hz:(canonicalRoute z.2).length=actualOrdinaryEllCoverLength432 z.2:=by rw [canonicalRoute_length];rfl
    rw [hz] at h
    unfold A C BP
    exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (by ring)
  let b:=fun z:HistTwo×LiftVector=>Classical.choose (rawTopNativePeriodizedEllCoverEventually432 steps row a c x q z)
  let K:=fun z:HistTwo×LiftVector=>f (b z) z
  have hev(z:HistTwo×LiftVector):∀ᶠ n in atTop,f n z=K z:=by
    filter_upwards [eventually_ge_atTop (b z)] with n hn
    exact Classical.choose_spec (rawTopNativePeriodizedEllCoverEventually432 steps row a c x q z) n hn
  have hK:Summable (fun z=>|K z|):=Summable.of_nonneg_of_le (fun _=>abs_nonneg _) (fun z=>hdom (b z) z) (hSum.mul_left BP)
  refine ⟨K,hK,hev,?_⟩
  apply tendsto_tsum_of_dominated_convergence (G:=ℝ) (f:=f) (g:=K) (hSum.mul_left BP)
  · intro z
    exact Tendsto.congr' ((hev z).mono (fun _ hn=>hn.symm)) tendsto_const_nhds
  · exact Filter.Eventually.of_forall (fun n z=>by simpa [Real.norm_eq_abs] using hdom n z)

def rawTopNativePeriodizedActualEllTensor432{k:ℕ}(steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (a:HistTwo)(c:Fin 3)(x:LiftVector)(q:Fin k→RawTopNativeLiftedJetSlot432)(n:ℕ):ℝ:=
  let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩
  letI : NeZero N.val:=⟨N.ne_zero⟩
  rawTopNativePhysicalPolarized432
    (fun A:RawTopPhysicalPotential432 N.val=>rawTopOrdinaryPhysicalFineTaylorE432 N steps row A
      (rawTopNativePeriodizeLiftSite432 (n:=N.val) x,a,c) k)
    (fun t=>rawTopNativePhysicalJetBasis432 (rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t)))

theorem rawTopNativePeriodizedActualEllTensorLimit432{k:ℕ}
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (a:HistTwo)(c:Fin 3)(x:LiftVector)(q:Fin k→RawTopNativeLiftedJetSlot432):
    ∃K:HistTwo×LiftVector→ℝ,Summable (fun z=>|K z|)∧
      Tendsto (rawTopNativePeriodizedActualEllTensor432 steps row a c x q) atTop (𝓝 (∑'z,K z)):=by
  obtain ⟨K,hK,hev,hLim⟩:=rawTopNativePeriodizedEllCoverLimit432 J steps hA hJ κmin hmin hκ row hRow a c x q
  refine ⟨K,hK,?_⟩
  apply Tendsto.congr' _ hLim
  filter_upwards [] with n
  let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩
  letI : NeZero N.val:=⟨N.ne_zero⟩
  have h:=rawTopNativeEllPolarTensorLiteral432 N J steps hA hJ κmin hmin hκ row hRow
    (rawTopNativePeriodizeLiftSite432 (n:=N.val) x,a,c) (fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t))
  exact h.symm

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePeriodizedEllCoverEventually432
#print axioms Step17Source.Occupied.Marked.rawTopNativePeriodizedEllCoverLimit432

#print axioms Step17Source.Occupied.Marked.rawTopNativePeriodizedActualEllTensorLimit432
