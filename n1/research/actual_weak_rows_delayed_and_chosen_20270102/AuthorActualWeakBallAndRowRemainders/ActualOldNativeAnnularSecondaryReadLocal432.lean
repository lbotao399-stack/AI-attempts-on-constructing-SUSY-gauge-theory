import ActualOldNativeAnnularSecondaryReadSet432
import OriginalActualPhysicalRowsBuild851
/-! Exact actual true transported secondary row on its complete
literal cut support. A local insertion field which agrees there
has the same whole row; no period-wide field identity required.
The same lift-hit/cut branches and all occurrences are retained. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualPhysicalRowsBuild851
  XuGap.ActualNativeCurvatureChord851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualOldNativeAnnularSecondaryTermReadLocal432
    {A B:Type}(T:FlatSymbol A B)(U V:Config n)(R:ℕ)(x y:Site n)
    (a:A)(b:B)(ca cb c:Fin 3)(μ ν:Fin 4)
    (hread:∀e∈actualOldNativeAnnularSecondaryReadSet432 x R,U e=V e):
    actualCanonicalGaugeCoefficient T U R x y a b ca cb*faceK U y μ ν c=
      actualCanonicalGaugeCoefficient T V R x y a b ca cb*faceK V y μ ν c:=by
  classical
  unfold actualCanonicalGaugeCoefficient
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  let z:=boundedLiftVector R u
  let p:=canonicalRoute z
  change (if p.length≤R ∧ endSigned x p=y then
    actualPhysicalFourierCoefficient T z a b*gaugeTransportEntry U x p ca cb else 0)*
      faceK U y μ ν c=_
  by_cases hp:p.length≤R ∧ endSigned x p=y
  · have hP:∀e∈actualRouteReads x p,U e=V e:=by
      intro e he
      apply hread e
      apply actualOldNativeAnnularSecondaryReadMem432 x R u μ ν e hp.1
      rw [actualOldNativeAnnularRouteReadAppend432]
      exact List.mem_append.mpr (Or.inl he)
    have hF:∀e∈actualRouteReads y (nativeSelectedFaceRoute μ ν),U e=V e:=by
      intro e he
      apply hread e
      apply actualOldNativeAnnularSecondaryReadMem432 x R u μ ν e hp.1
      rw [actualOldNativeAnnularRouteReadAppend432,hp.2]
      exact List.mem_append.mpr (Or.inr he)
    have hP0:=actualTransportReads U V x p hP
    have hF0:=actualTransportReads U V y (nativeSelectedFaceRoute μ ν) hF
    have hF1:faceK U y μ ν c=faceK V y μ ν c:=by
      unfold faceK
      rw [←actualOldNativeAnnularFineFaceRoute432,←actualOldNativeAnnularFineFaceRoute432,hF0]
    simp only [z,p,hp,if_true,gaugeTransportEntry,hP0,hF1]
  · simp only [z,p,hp,if_false,zero_mul]

theorem actualOldNativeAnnularSecondaryRowReadLocal432
    {A B:Type}{J:Type}[Fintype J](T:FlatSymbol A B)(U V:Config n)(R:ℕ)
    (x:Site n)(a:A)(ca:Fin 3)
    (y:J→Site n)(b:J→B)(cb c:J→Fin 3)(μ ν:J→Fin 4)
    (hread:∀e∈actualOldNativeAnnularSecondaryReadSet432 x R,U e=V e):
    (∑j:J,actualCanonicalGaugeCoefficient T U R x (y j) a (b j) ca (cb j)*
      faceK U (y j) (μ j) (ν j) (c j))=
    (∑j:J,actualCanonicalGaugeCoefficient T V R x (y j) a (b j) ca (cb j)*
      faceK V (y j) (μ j) (ν j) (c j)):=by
  apply Finset.sum_congr rfl
  intro j _
  exact actualOldNativeAnnularSecondaryTermReadLocal432 T U V R x (y j) a (b j)
    ca (cb j) (c j) (μ j) (ν j) hread
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularSecondaryTermReadLocal432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularSecondaryRowReadLocal432
