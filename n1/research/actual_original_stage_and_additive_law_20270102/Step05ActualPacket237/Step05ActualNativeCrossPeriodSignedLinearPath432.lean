import Step05ActualNativeLiftedBasisNoAlias432
import Step05ActualNativeSignedPathEnergyGeneric432

/-! Exact local period independence of the original signed linear
path read, including the physical stored predecessor in each negative
step. The same ordered occurrence roster is used; no shortest path
or arbitrary fitted coefficient enters. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators
variable {n m:ℕ}[NeZero n][NeZero m]

theorem rawTopNativeCrossPeriodSignedLinearPath432(v:Link n→ℝ)(w:Link m→ℝ)
    (x:LiftVector)(p:List Step)
    (hRead:∀d∈rawTopNativeLiftedPathDescriptors432 x p,
      v (rawTopNativePeriodizeLiftDescriptor432 (n:=n) d).1=
      w (rawTopNativePeriodizeLiftDescriptor432 (n:=m) d).1):
    sumSigned v (rawTopNativePeriodizeLiftSite432 (n:=n) x) p=
      sumSigned w (rawTopNativePeriodizeLiftSite432 (n:=m) x) p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    have hD:=hRead (rawTopNativeLiftedStepDescriptor432 x s) (by simp [rawTopNativeLiftedPathDescriptors432])
    rw [rawTopNativePeriodizedStepDescriptor432,rawTopNativePeriodizedStepDescriptor432] at hD
    have hs:stepVal v (rawTopNativePeriodizeLiftSite432 (n:=n) x) s=
      stepVal w (rawTopNativePeriodizeLiftSite432 (n:=m) x) s:=by
      cases s
      · exact hD
      · exact congrArg Neg.neg hD
    have hp:∀d∈rawTopNativeLiftedPathDescriptors432 (rawTopNativeLiftedStepEnd432 x s) p,
      v (rawTopNativePeriodizeLiftDescriptor432 (n:=n) d).1=
      w (rawTopNativePeriodizeLiftDescriptor432 (n:=m) d).1:=by
      intro d hd
      exact hRead d (by simp [rawTopNativeLiftedPathDescriptors432,hd])
    simp only [sumSigned,hs,←rawTopNativePeriodizedStepEnd432]
    rw [ih _ hp]

theorem rawTopNativeCrossPeriodSignedBasisPath432(P:ℕ)(hn:2*P<n)(hm:2*P<m)
    (q:RawTopNativeLiftedJetSlot432)(hq:∀i,|q.1.1 i|≤(P:ℤ))(x:LiftVector)(p:List Step)(c:Fin 3)
    (hDesc:∀d∈rawTopNativeLiftedPathDescriptors432 x p,∀i,|d.1.1 i|≤(P:ℤ)):
    sumSigned (fun e=>rawTopNativePhysicalJetBasis432 (rawTopNativePeriodizeLiftJet432 (n:=n) q) e c)
      (rawTopNativePeriodizeLiftSite432 (n:=n) x) p=
    sumSigned (fun e=>rawTopNativePhysicalJetBasis432 (rawTopNativePeriodizeLiftJet432 (n:=m) q) e c)
      (rawTopNativePeriodizeLiftSite432 (n:=m) x) p:=by
  apply rawTopNativeCrossPeriodSignedLinearPath432
  intro d hd
  let s:RawTopNativeLiftedJetSlot432:=(d.1,c)
  have hs:∀i,|s.1.1 i|≤(P:ℤ):=hDesc d hd
  exact (rawTopNativeLiftedBasisRead432 P hn q s hq hs).trans (rawTopNativeLiftedBasisRead432 P hm q s hq hs).symm

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCrossPeriodSignedLinearPath432
#print axioms Step17Source.Occupied.Marked.rawTopNativeCrossPeriodSignedBasisPath432
