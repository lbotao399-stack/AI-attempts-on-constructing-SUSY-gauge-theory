import ActualOldNativeAnnularSecondaryReadSet432
import OriginalActualPhysicalRowsBuild851
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualPhysicalRowsBuild851
  XuGap.ActualNativeCurvatureChord851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]

/-- Exact whole original cut coefficient itself (not merely its
product with the terminal field), on the complete literal path
roster. Therefore row-L1 variation on the local arc transfers to
the actual held coefficient for every output, including zero hits. -/
theorem actualOldNativeAnnularSecondaryCoefficientReadLocal432
    {A B:Type}(T:FlatSymbol A B)(U V:Config n)(R:ℕ)(x y:Site n)
    (a:A)(b:B)(ca cb:Fin 3)
    (hread:∀e∈actualOldNativeAnnularSecondaryReadSet432 x R,U e=V e):
    actualCanonicalGaugeCoefficient T U R x y a b ca cb=
      actualCanonicalGaugeCoefficient T V R x y a b ca cb:=by
  classical
  unfold actualCanonicalGaugeCoefficient
  apply Finset.sum_congr rfl
  intro u _
  let z:=boundedLiftVector R u
  let p:=canonicalRoute z
  change (if p.length≤R ∧ endSigned x p=y then
    actualPhysicalFourierCoefficient T z a b*gaugeTransportEntry U x p ca cb else 0)=_
  by_cases hp:p.length≤R ∧ endSigned x p=y
  · have hP:∀e∈actualRouteReads x p,U e=V e:=by
      intro e he
      apply hread e
      apply actualOldNativeAnnularSecondaryReadMem432 x R u 0 1 e hp.1
      rw [actualOldNativeAnnularRouteReadAppend432]
      exact List.mem_append.mpr (Or.inl he)
    have hP0:=actualTransportReads U V x p hP
    simp only [z,p,hp,if_true,gaugeTransportEntry,hP0]
  · simp only [z,p,hp,if_false]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularSecondaryCoefficientReadLocal432
