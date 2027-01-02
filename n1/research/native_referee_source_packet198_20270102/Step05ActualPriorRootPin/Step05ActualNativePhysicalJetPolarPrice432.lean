import Step05ActualNativePhysicalJetSupport432
import Step05ActualNativePhysicalJetPolarPriceCore432
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators
variable {n:ℕ}[NeZero n]
theorem rawTopNativePhysicalCovPolarZeroOutside432{k:ℕ}(q:Fin k→RawTopNativePhysicalJetSlot432 n)
    (x:Site n)(p:List Step)(i j:Fin 4)(c:Fin 3)(s:Fin k)
    (hs:(q s).1∉rawTopNativeCovReadLinks432 x p i j):
    rawTopNativePhysicalPolarized432 (fun A=>rawTopPhysicalCovFaceCoeff432 A x p i j k c)
      (fun t=>rawTopNativePhysicalJetBasis432 (q t))=0:=by
  apply rawTopNativePhysicalCovPolarAbsent432 _ s
  intro l hl a
  have hn:(l,a)≠q s:=by intro h;exact hs ((congrArg Prod.fst h) ▸ hl)
  simp [rawTopNativePhysicalJetBasis432,hn]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalCovPolarZeroOutside432
