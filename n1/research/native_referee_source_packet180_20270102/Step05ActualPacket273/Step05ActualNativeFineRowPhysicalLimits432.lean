import Step05ActualNativeFineP3P4RootTensor432
import Step05ActualNativeEllPolarizedBeforePeriodLimit432

/-! Original actual unsigned F/E numbered fine row tensor at a fixed
true lifted site and marked slots. Direct F stabilizes on its exact
four-face; actual old ell E converges by its true weighted cover. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Filter

theorem rawTopNativeFineFRowPhysicalEventually432{k:ℕ}(a:HistTwo)(c:Fin 3)(x:LiftVector)(q:Fin k→RawTopNativeLiftedJetSlot432):
    ∃b:ℕ,∀n≥b,
      (letI : NeZero (n+1):=⟨Nat.succ_ne_zero n⟩
       rawTopNativeFineFRowTensor432 k a c (rawTopNativePeriodizeLiftSite432 (n:=n+1) x)
         (fun t=>rawTopNativePeriodizeLiftJet432 (n:=n+1) (q t)))=
      (letI : NeZero (b+1):=⟨Nat.succ_ne_zero b⟩
       rawTopNativeFineFRowTensor432 k a c (rawTopNativePeriodizeLiftSite432 (n:=b+1) x)
         (fun t=>rawTopNativePeriodizeLiftJet432 (n:=b+1) (q t))):=by
  obtain ⟨P,hP⟩:=rawTopNativeCrossPeriodCovPolarEventually432 q x []
    (orderedFaceAxis a 0) (orderedFaceAxis a 1) c
  refine ⟨2*P,?_⟩
  intro n hn
  letI : NeZero (n+1):=⟨Nat.succ_ne_zero n⟩
  letI : NeZero (2*P+1):=⟨Nat.succ_ne_zero (2*P)⟩
  have h:=hP (n+1) (2*P+1) (by omega) (by omega)
  unfold rawTopNativeFineFRowTensor432 rawTopNativeFinePolarTensor432
  simp_rw [rawTopNativePhysicalCovNilCoeff432] at h
  exact h

theorem rawTopNativeFineERowPhysicalLimit432{k:ℕ}
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (a:HistTwo)(c:Fin 3)(x:LiftVector)(q:Fin k→RawTopNativeLiftedJetSlot432):
    CauchySeq (fun n:ℕ=>letI : NeZero (n+1):=⟨Nat.succ_ne_zero n⟩
      rawTopNativeFineERowTensor432 k steps row a c (rawTopNativePeriodizeLiftSite432 (n:=n+1) x)
        (fun t=>rawTopNativePeriodizeLiftJet432 (n:=n+1) (q t))):=by
  obtain ⟨K,hK,hLim⟩:=rawTopNativePeriodizedActualEllTensorLimit432 J steps hA hJ κmin hmin hκ row hRow a c x q
  apply Tendsto.cauchySeq (x:=∑'z,K z)
  apply hLim.congr'
  filter_upwards [] with n
  let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩
  letI : NeZero N.val:=⟨N.ne_zero⟩
  exact rawTopNativeEllPolarTensorLiteral432 N J steps hA hJ κmin hmin hκ row hRow
    (rawTopNativePeriodizeLiftSite432 (n:=N.val) x,a,c) (fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t))
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFineFRowPhysicalEventually432
#print axioms Step17Source.Occupied.Marked.rawTopNativeFineERowPhysicalLimit432
