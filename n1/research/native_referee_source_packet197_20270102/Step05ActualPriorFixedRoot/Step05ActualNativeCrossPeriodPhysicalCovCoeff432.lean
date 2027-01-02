import Step05ActualNativeLiftedBasisNoAlias432
import Step05ActualNativePhysicalDescriptorCore432

/-! Exact old direct physical compact Taylor coefficient on two periods
using the same literal integer-cover occurrence list. The equality is
local on the actual read support, includes negative predecessor and
all repeated occurrences, and does not identify arbitrary wrapped
fields. This is the local comparison needed before estimating tails. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators
variable {n m:ℕ}[NeZero n][NeZero m]

def rawTopNativeLiftedPathEnd432(x:LiftVector):List Step→LiftVector
  | []=>x
  | s::p=>rawTopNativeLiftedPathEnd432 (rawTopNativeLiftedStepEnd432 x s) p

theorem rawTopNativePeriodizedPathEnd432(x:LiftVector)(p:List Step):
    rawTopNativePeriodizeLiftSite432 (n:=n) (rawTopNativeLiftedPathEnd432 x p)=
      endSigned (rawTopNativePeriodizeLiftSite432 (n:=n) x) p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp only [rawTopNativeLiftedPathEnd432,ih,rawTopNativePeriodizedStepEnd432]
    rfl

theorem rawTopNativeCrossPeriodPathCoeff432(A:RawTopPhysicalPotential432 n)(B:RawTopPhysicalPotential432 m)
    (x:LiftVector)(p:List Step)
    (hRead:∀d∈rawTopNativeLiftedPathDescriptors432 x p,∀c:Fin 3,
      A (rawTopNativePeriodizeLiftDescriptor432 (n:=n) d).1 c=
      B (rawTopNativePeriodizeLiftDescriptor432 (n:=m) d).1 c)(k:ℕ):
    rawTopPhysicalPathCoeff432 A (rawTopNativePeriodizeLiftSite432 (n:=n) x) p k=
    rawTopPhysicalPathCoeff432 B (rawTopNativePeriodizeLiftSite432 (n:=m) x) p k:=by
  induction p generalizing x k with
  | nil=>rfl
  | cons s p ih=>
    let d:=rawTopNativeLiftedStepDescriptor432 x s
    have hd:d∈rawTopNativeLiftedPathDescriptors432 x (s::p):=by simp [d,rawTopNativeLiftedPathDescriptors432]
    have hM:rawTopPhysicalStoredMatrix432 A (rawTopNativePeriodizeLiftDescriptor432 (n:=n) d).1=
        rawTopPhysicalStoredMatrix432 B (rawTopNativePeriodizeLiftDescriptor432 (n:=m) d).1:=by
      unfold rawTopPhysicalStoredMatrix432
      exact Finset.sum_congr rfl (fun c _=>by rw [hRead d hd c])
    have hSigned:rawTopPhysicalSignedMatrix432 A (rawTopNativePeriodizeLiftSite432 (n:=n) x) s=
        rawTopPhysicalSignedMatrix432 B (rawTopNativePeriodizeLiftSite432 (n:=m) x) s:=by
      unfold d at hM
      rw [rawTopNativePeriodizedStepDescriptor432,rawTopNativePeriodizedStepDescriptor432] at hM
      cases s
      · exact hM
      · exact congrArg Neg.neg hM
    have hp:∀d∈rawTopNativeLiftedPathDescriptors432 (rawTopNativeLiftedStepEnd432 x s) p,∀c:Fin 3,
        A (rawTopNativePeriodizeLiftDescriptor432 (n:=n) d).1 c=
        B (rawTopNativePeriodizeLiftDescriptor432 (n:=m) d).1 c:=by
      intro d hd c
      exact hRead d (by simp [rawTopNativeLiftedPathDescriptors432,hd]) c
    simp only [rawTopPhysicalPathCoeff432,hSigned,←rawTopNativePeriodizedStepEnd432]
    apply Finset.sum_congr rfl
    intro a _
    rw [ih (rawTopNativeLiftedStepEnd432 x s) hp (k-a)]

def rawTopNativeLiftedCovDescriptors432(x:LiftVector)(p:List Step)(i j:Fin 4):List RawTopNativeLiftedDescriptor432:=
  rawTopNativeLiftedPathDescriptors432 x p++rawTopNativeLiftedPathDescriptors432 (rawTopNativeLiftedPathEnd432 x p) (rawTopPhysicalFaceRoute432 i j)

theorem rawTopNativeCrossPeriodCovCoeff432(A:RawTopPhysicalPotential432 n)(B:RawTopPhysicalPotential432 m)
    (x:LiftVector)(p:List Step)(i j:Fin 4)(hRead:∀d∈rawTopNativeLiftedCovDescriptors432 x p i j,∀a:Fin 3,
      A (rawTopNativePeriodizeLiftDescriptor432 (n:=n) d).1 a=
      B (rawTopNativePeriodizeLiftDescriptor432 (n:=m) d).1 a)(k:ℕ)(c:Fin 3):
    rawTopPhysicalCovFaceCoeff432 A (rawTopNativePeriodizeLiftSite432 (n:=n) x) p i j k c=
    rawTopPhysicalCovFaceCoeff432 B (rawTopNativePeriodizeLiftSite432 (n:=m) x) p i j k c:=by
  have hp:∀d∈rawTopNativeLiftedPathDescriptors432 x p,∀a:Fin 3,
      A (rawTopNativePeriodizeLiftDescriptor432 (n:=n) d).1 a=
      B (rawTopNativePeriodizeLiftDescriptor432 (n:=m) d).1 a:=
    fun d hd=>hRead d (by simp [rawTopNativeLiftedCovDescriptors432,hd])
  have hf:∀d∈rawTopNativeLiftedPathDescriptors432 (rawTopNativeLiftedPathEnd432 x p) (rawTopPhysicalFaceRoute432 i j),∀a:Fin 3,
      A (rawTopNativePeriodizeLiftDescriptor432 (n:=n) d).1 a=
      B (rawTopNativePeriodizeLiftDescriptor432 (n:=m) d).1 a:=
    fun d hd=>hRead d (by simp [rawTopNativeLiftedCovDescriptors432,hd])
  have hFace(k:ℕ):rawTopPhysicalFaceLieCoeff432 A (endSigned (rawTopNativePeriodizeLiftSite432 (n:=n) x) p) i j k=
      rawTopPhysicalFaceLieCoeff432 B (endSigned (rawTopNativePeriodizeLiftSite432 (n:=m) x) p) i j k:=by
    unfold rawTopPhysicalFaceLieCoeff432 rawTopPhysicalFaceCoeff432
    simp only [←rawTopNativePeriodizedPathEnd432]
    rw [rawTopNativeCrossPeriodPathCoeff432 A B _ _ hf]
  unfold rawTopPhysicalCovFaceCoeff432
  simp_rw [rawTopNativeCrossPeriodPathCoeff432 A B x p hp,hFace]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCrossPeriodPathCoeff432
#print axioms Step17Source.Occupied.Marked.rawTopNativeCrossPeriodCovCoeff432
