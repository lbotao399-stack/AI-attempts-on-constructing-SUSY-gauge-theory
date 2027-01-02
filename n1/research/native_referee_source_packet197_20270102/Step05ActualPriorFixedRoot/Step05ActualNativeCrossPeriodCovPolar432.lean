import Step05ActualNativeCrossPeriodPhysicalCovCoeff432

/-! Period-independent local numbered actual covariant curvature
coefficient. A genuine bounded cover word and all numbered input
labels fit strictly inside both periods. No loss of repeated slots:
the full literal subset-polarization sum is preserved. -/
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix
variable {n m:ℕ}[NeZero n][NeZero m]

theorem rawTopNativeCrossPeriodCovPolar432{k:ℕ}(P:ℕ)(hn:2*P<n)(hm:2*P<m)
    (q:Fin k→RawTopNativeLiftedJetSlot432)(x:LiftVector)(p:List Step)(i j:Fin 4)(c:Fin 3)
    (hq:∀t a,|(q t).1.1 a|≤(P:ℤ))
    (hPath:∀d∈rawTopNativeLiftedCovDescriptors432 x p i j,∀a,|d.1.1 a|≤(P:ℤ)):
    rawTopNativePhysicalPolarized432
      (fun A=>rawTopPhysicalCovFaceCoeff432 A (rawTopNativePeriodizeLiftSite432 (n:=n) x) p i j k c)
      (fun t=>rawTopNativePhysicalJetBasis432 (rawTopNativePeriodizeLiftJet432 (n:=n) (q t)))=
    rawTopNativePhysicalPolarized432
      (fun B=>rawTopPhysicalCovFaceCoeff432 B (rawTopNativePeriodizeLiftSite432 (n:=m) x) p i j k c)
      (fun t=>rawTopNativePhysicalJetBasis432 (rawTopNativePeriodizeLiftJet432 (n:=m) (q t))):=by
  classical
  let A:=fun S:Finset (Fin k)=>fun (e:Link n)(c:Fin 3)=>∑t∈S,
    rawTopNativePhysicalJetBasis432 (rawTopNativePeriodizeLiftJet432 (n:=n) (q t)) e c
  let B:=fun S:Finset (Fin k)=>fun (e:Link m)(c:Fin 3)=>∑t∈S,
    rawTopNativePhysicalJetBasis432 (rawTopNativePeriodizeLiftJet432 (n:=m) (q t)) e c
  let F:=fun S:Finset (Fin k)=>rawTopPhysicalCovFaceCoeff432 (A S) (rawTopNativePeriodizeLiftSite432 (n:=n) x) p i j k c
  let G:=fun S:Finset (Fin k)=>rawTopPhysicalCovFaceCoeff432 (B S) (rawTopNativePeriodizeLiftSite432 (n:=m) x) p i j k c
  have hAB(S:Finset (Fin k)):F S=G S:=by
    change rawTopPhysicalCovFaceCoeff432 (A S) (rawTopNativePeriodizeLiftSite432 (n:=n) x) p i j k c=
      rawTopPhysicalCovFaceCoeff432 (B S) (rawTopNativePeriodizeLiftSite432 (n:=m) x) p i j k c
    apply rawTopNativeCrossPeriodCovCoeff432
    intro d hd a
    unfold A B
    apply Finset.sum_congr rfl
    intro t _
    let s:RawTopNativeLiftedJetSlot432:=(d.1,a)
    change rawTopNativePhysicalJetBasis432 (rawTopNativePeriodizeLiftJet432 (n:=n) (q t))
        (rawTopNativePeriodizeLiftJet432 (n:=n) s).1 (rawTopNativePeriodizeLiftJet432 (n:=n) s).2=
      rawTopNativePhysicalJetBasis432 (rawTopNativePeriodizeLiftJet432 (n:=m) (q t))
        (rawTopNativePeriodizeLiftJet432 (n:=m) s).1 (rawTopNativePeriodizeLiftJet432 (n:=m) s).2
    rw [rawTopNativeLiftedBasisRead432 P hn (q t) s (hq t) (hPath d hd),
      rawTopNativeLiftedBasisRead432 P hm (q t) s (hq t) (hPath d hd)]
  change (∑S:Finset (Fin k),(-1:ℝ)^(k-S.card)*F S)/(k.factorial:ℝ)=
    (∑S:Finset (Fin k),(-1:ℝ)^(k-S.card)*G S)/(k.factorial:ℝ)
  simp_rw [hAB]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCrossPeriodCovPolar432
