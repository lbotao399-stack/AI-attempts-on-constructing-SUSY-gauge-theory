import ActualOldUncutPhysicalCanonicalWaveCoreUnified432
import ActualOldNativeWaveEndpointCore432
import Step05ActualNativeFineClassicalUnified432
import Step05ActualNativeFineLinear432

/-! Exact complex-linear extension of the actual physical one-jet
ell convolution. Its action on a physical native wave is the actual
old symbol, not a substituted row. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩

def rawTopNativeComplexFineCurl432(A:Link N.val→Fin 3→ℂ)(e:Site N.val×HistTwo×Fin 3):ℂ:=
  let x:=e.1
  let i:=orderedFaceAxis e.2.1 0
  let j:=orderedFaceAxis e.2.1 1
  let c:=e.2.2
  A (x,i) c+A (advance x i,j) c-A (advance x j,i) c-A (x,j) c

def rawTopNativeComplexEll432(steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (F:Site N.val×HistTwo×Fin 3→ℂ)(e:Site N.val×HistTwo×Fin 3):ℂ:=
  ∑'z:LiftVector,∑q:HistTwo,(rawTopOriginalEllCoeff432 steps row z e.2.1 q:ℂ)*
    F (endSigned e.1 (canonicalRoute z),q,e.2.2)

theorem rawTopNativeComplexFineCurlRealRead432(A:RawTopPhysicalPotential432 N.val)(e:Site N.val×HistTwo×Fin 3):
    (rawTopOrdinaryPhysicalFineTaylorF432 N A e 1:ℂ)=
      rawTopNativeComplexFineCurl432 (fun e c=>(A e c:ℂ)) e:=by
  rw [rawTopOrdinaryPhysicalFineTaylorF432,rawTopPhysicalFaceCoeffOne432]
  unfold rawTopNativeComplexFineCurl432
  simp [XuGap.ActualNativeAdditiveAxialCurl851.curl]

theorem rawTopNativeComplexEllRealRead432(steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (A:RawTopPhysicalPotential432 N.val)(e:Site N.val×HistTwo×Fin 3):
    (rawTopOrdinaryPhysicalFineTaylorE432 N steps row A e 1:ℂ)=
      rawTopNativeComplexEll432 steps row
        (rawTopNativeComplexFineCurl432 (fun e c=>(A e c:ℂ))) e:=by
  unfold rawTopOrdinaryPhysicalFineTaylorE432 rawTopNativeComplexEll432
  rw [Complex.ofReal_tsum]
  congr 1
  funext z
  simp only [Complex.ofReal_sum,Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro q _
  rw [rawTopPhysicalCovFaceCoeffOne432]
  unfold rawTopNativeComplexFineCurl432
  simp [XuGap.ActualNativeAdditiveAxialCurl851.curl]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeComplexFineCurlRealRead432
#print axioms Step17Source.Occupied.Marked.rawTopNativeComplexEllRealRead432
