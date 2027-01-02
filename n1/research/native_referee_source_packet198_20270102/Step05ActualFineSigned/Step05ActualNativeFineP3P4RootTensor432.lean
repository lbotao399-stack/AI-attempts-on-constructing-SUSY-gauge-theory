import Step05ActualNativeFinePolarRootTensor432
import Step05ActualNativeTensorConcat432

/-! Literal fine P3/P4 tensor decomposition of the original physical
Wilson and old ell row. Degree three is F1F2/E1E2; degree four
F1F3+F2²/2 and E1E3+E2²/2, plus the Wilson color-contracted
quartic once per face. Numbered slots are never collapsed. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix.Norms.L2Operator
variable {n m:ℕ}[NeZero n][NeZero m]
local instance fineTensorMetric:PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
local notation "S"=>RawTopNativePhysicalJetSlot432 n
local notation "R"=>Site n

def rawTopNativeFineFRowTensor432(k:ℕ)(a:HistTwo)(c:Fin 3):R→(Fin k→S)→ℝ:=
  rawTopNativeFinePolarTensor432 a c

def rawTopNativeFineERowTensor432(k:ℕ)(steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (a:HistTwo)(c:Fin 3):R→(Fin k→S)→ℝ:=
  rawTopNativeEllPolarizedTensor432 steps row a c

def rawTopNativeFineP3RootTensor432(steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (x:R)(q:Fin 3→S):ℝ:=
  ∑a:HistTwo,∑c:Fin 3,
    (row.cdfine*rawTopNativeTensorConcat432 (rawTopNativeFineFRowTensor432 1 a c) (rawTopNativeFineFRowTensor432 2 a c) x q+
    rawTopNativeTensorConcat432 (rawTopNativeFineERowTensor432 1 steps row a c) (rawTopNativeFineERowTensor432 2 steps row a c) x q)

def rawTopNativeFineP4WilsonQuarticTensor432(a:HistTwo)(x:R)(q:Fin 4→S):ℝ:=
  ∑c:Fin 3,∑d:Fin 3,rawTopNativeTensorConcat432
    (rawTopNativeTensorConcat432 (rawTopNativeFineFRowTensor432 1 a c) (rawTopNativeFineFRowTensor432 1 a c))
    (rawTopNativeTensorConcat432 (rawTopNativeFineFRowTensor432 1 a d) (rawTopNativeFineFRowTensor432 1 a d)) x q

def rawTopNativeFineP4RootTensor432(steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (x:R)(q:Fin 4→S):ℝ:=
  (∑a:HistTwo,∑c:Fin 3,
    (row.cdfine*(rawTopNativeTensorConcat432 (rawTopNativeFineFRowTensor432 1 a c) (rawTopNativeFineFRowTensor432 3 a c) x q+
      (1/2:ℝ)*rawTopNativeTensorConcat432 (rawTopNativeFineFRowTensor432 2 a c) (rawTopNativeFineFRowTensor432 2 a c) x q)+
    rawTopNativeTensorConcat432 (rawTopNativeFineERowTensor432 1 steps row a c) (rawTopNativeFineERowTensor432 3 steps row a c) x q+
      (1/2:ℝ)*rawTopNativeTensorConcat432 (rawTopNativeFineERowTensor432 2 steps row a c) (rawTopNativeFineERowTensor432 2 steps row a c) x q))+
  (row.cdfine/8)*∑a:HistTwo,rawTopNativeFineP4WilsonQuarticTensor432 a x q

def rawTopNativeFineTensorAnchor432(L:ℕ)(q:S):NativeSite m:=nativeCenteredParent L q.1.1

theorem rawTopNativeFineFRowTensorRootPrice432(k L:ℕ)(hn:n=L*m)(η:ℝ)(hη:0<η)(a:HistTwo)(c:Fin 3):
    let ρ:=rawTopNativeJetAbsorbRate432 η k
    let B:=rawTopNativeJetTensorCap432 k c*rawTopNativeJetPolyCap432 k η*Real.exp (2*η)
    ∀x:R,∑q:Fin k→S,rawTopNativeTensorRootWeight432
      (nativeCenteredParent (m:=m) L) (rawTopNativeFineTensorAnchor432 (m:=m) L) ρ
      (rawTopNativeFineFRowTensor432 k a c) x q≤B:=by
  intro ρ B x
  simpa only [ρ,B,rawTopNativeTensorRootWeight432,rawTopNativeFineTensorAnchor432,
    rawTopNativeFineFRowTensor432,rawTopNativeEllPolarizedWeight432,mul_comm] using
    (rawTopNativeFinePolarRootPinMass432 (k:=k) L hn η hη a c).1 x

theorem rawTopNativeFineERowTensorRootPrice432(k L:ℕ)(hn:n=L*m)
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)(a:HistTwo)(c:Fin 3):
    let η:=actualOldHistUniformContourWidth432 J κmin row/4
    let ρ:=rawTopNativeJetAbsorbRate432 η k
    let B:=rawTopNativeJetTensorCap432 k c*rawTopNativeJetPolyCap432 k η*Real.exp (2*η)*
      (Fintype.card HistTwo:ℝ)*actualOldUniformEllWeightedMass432 J κmin row
    ∀x:R,∑q:Fin k→S,rawTopNativeTensorRootWeight432
      (nativeCenteredParent (m:=m) L) (rawTopNativeFineTensorAnchor432 (m:=m) L) ρ
      (rawTopNativeFineERowTensor432 k steps row a c) x q≤B:=by
  intro η ρ B x
  simpa only [η,ρ,B,rawTopNativeTensorRootWeight432,rawTopNativeFineTensorAnchor432,rawTopNativeFineERowTensor432,
    rawTopNativeEllPolarizedWeight432,mul_comm] using
    rawTopNativeEllPolarizedRootCap432 (k:=k) L hn J steps hA hJ κmin hmin hκ row hRow a c x

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFineFRowTensorRootPrice432
#print axioms Step17Source.Occupied.Marked.rawTopNativeFineERowTensorRootPrice432
