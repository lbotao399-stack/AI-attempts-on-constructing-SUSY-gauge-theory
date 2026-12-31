import ActualOldSingleGridGaugeHistory432
import ActualStationaryScalarHav432

/-! Old single-grid stationary unit metric, same bare Wilson history.
Do not evaluate hard-two cumulative gauge H at empty hs.
This replaces that one history read in the actual existing R/J
averaged scalar machinery. One true physical normalized coefficient
uf=2 moment, original raw clipped coarse Scl used separately. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948
open XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
variable {N M:ℕ+}{Read:Type}

def actualOldStationaryMetric432 (gaugeHs:List ActualOrdinaryHistoryStep)
    (σ:ℝ)(p:HistMomentum):Matrix HistTwo HistTwo ℂ:=
  actualModifiedH (actualOldDiagonalHistory432 gaugeHs) σ p

theorem actualOldStationaryMetric_zero432 (gaugeHs:List ActualOrdinaryHistoryStep)(σ:ℝ):
    actualOldStationaryMetric432 gaugeHs σ 0=1:=by
  exact actualStationaryModifiedHAtZero _ (actualOldHistoryNormalized432 gaugeHs) σ

def actualOldStationaryUnitKernel432 (gaugeHs:List ActualOrdinaryHistoryStep)
    (σ:ℝ)(z:LiftVector)(p q:ActualStationaryPlane):ℝ:=
  actualPhysicalFourierCoefficient
    (restrictActualRealMomentum (actualOldStationaryMetric432 gaugeHs σ))
    z (actualStationaryPlaneHistFace p) (actualStationaryPlaneHistFace q)

def actualOldStationaryUnitCoeff432 (gaugeHs:List ActualOrdinaryHistoryStep)
    (σ:ℝ)(z:LiftVector)(p q:ActualStationaryPlane):ℝ:=
  (1/2:ℝ)*actualOldStationaryUnitKernel432 gaugeHs σ z p q

theorem actualOldStationaryUnitMoment432 (gaugeHs:List ActualOrdinaryHistoryStep)
    (σ:ℝ)(p q:ActualStationaryPlane)
    (hFourier:(∑' z:LiftVector,actualOldStationaryUnitKernel432 gaugeHs σ z p q)=
      (actualOldStationaryMetric432 gaugeHs σ 0
        (actualStationaryPlaneHistFace p) (actualStationaryPlaneHistFace q)).re):
    (∑' z:LiftVector,actualOldStationaryUnitCoeff432 gaugeHs σ z p q)=
      if p=q then (1/2:ℝ) else 0:=by
  simp only [actualOldStationaryUnitCoeff432,tsum_mul_left,hFourier,
    actualOldStationaryMetric_zero432]
  by_cases hp:p=q
  · subst q
    simp
  · have hne:=fun h=>hp (actualStationaryPlaneHistFace_injective h)
    simp [Matrix.one_apply,hp,hne]

def actualOldStationaryUnitPairValue432
    (gaugeHs:List ActualOrdinaryHistoryStep)(σ:ℝ)(U:Paper.GaugeField M)
    (u:Paper.Lattice M)(p:ActualStationaryFirstUnitKey):ℂ:=
  (actualOldStationaryUnitCoeff432 gaugeHs σ p.shift p.first p.second:ℂ)*
    ∑c:Fin 3,actualStationaryBasedValue U u (actualStationaryFirstUnitLeft p) c*
      actualStationaryBasedValue U u (actualStationaryFirstUnitRight p) c

def actualOldStationaryScalarAveragedJBank432
    (gaugeHs:List ActualOrdinaryHistoryStep)(σ:ℝ)(U:Paper.GaugeField N)
    (cut:Paper.Lattice N)(stride:ℕ)(a:ℝ)
    (keep:Finset (ActualFirstStationaryUnitRootKey N)):
    PathMatrix (Slot N) (Slot N) where
  Path i j:={p:ActualStationaryUnitHKey keep //
    i=j ∧ actualFirstStationaryScalarRootSlot cut (actualStationaryUnitHRoot keep p)=i}
  finite i j:=by classical infer_instance
  coef _ _ p:=
    let k:=p.val
    (1/((Fintype.card (Paper.Lattice N):ℂ)*(Fintype.card ActualStationaryHChannel:ℂ))) *
      actualOldStationaryUnitPairValue432 gaugeHs σ
        (actualStationaryHPullField k.2.1 k.1 U) k.2.2.val.1 k.2.2.val.2
  weight _ _ p:=Real.exp (a*stride*(actualFirstStationaryUnitRootLength p.val.2.2.val))
  weight_nonneg _ _ _:=le_of_lt (Real.exp_pos _)

def actualOldStationaryScalarAveragedIout432
    (inc:ActualStationaryAxisIncidence N)(B:ActualStationaryScalarTensor N)
    (gaugeHs:List ActualOrdinaryHistoryStep)(σ:ℝ)
    (U:Paper.GaugeField N)(cut:Paper.Lattice N)(stride:ℕ)(a:ℝ)
    (keepR:Finset (ActualFirstStationaryScalarRootKey inc))
    (keepJ:Finset (ActualFirstStationaryUnitRootKey N)):
    PathMatrix (Slot N) (Slot N):=
  actualStationaryIoutPath432
    (actualStationaryScalarAveragedRBank inc B U cut stride a keepR)
    (actualOldStationaryScalarAveragedJBank432 gaugeHs σ U cut stride a keepJ)
    (actualStationaryMeasuredUf inc B:ℂ)

/-- Positive first scalar exponent: current old first graph/log
on same physical held X, actual measured scalar Rout, true old
new gauge history [step] unit metric and raw clipped Scl.
Incoming scalar exactly zero initially. Scl must be built from
the literal raw coarse physical field, not repaired Ustar.
Finite keep is actual retained labeled roster, never the full
moment used to define uf. -/
def actualOldFirstScalarComplete432
    (s:ActualSmoothOccupiedStep)(B:ActualOrdinaryCumulativeHeldBundle N M Read)
    (cutC:Paper.Lattice M)(step:ActualOrdinaryHistoryStep)(σout:ℝ)
    (inc:ActualStationaryAxisIncidence M)(Rout:ActualStationaryScalarTensor M)
    (a lo hi:ℝ)
    (keepR:Finset (ActualFirstStationaryScalarRootKey inc))
    (keepJ:Finset (ActualFirstStationaryUnitRootKey M))
    (keepLog:Finset (ActualOrdinaryCompressionLogKey B))
    (Scl:PathMatrix (Slot M) (Slot M)):PathMatrix (Slot M) (Slot M):=
  let R:=actualStationaryScalarAveragedRBank inc Rout B.located.Ustar cutC s.L a keepR
  let J:=actualOldStationaryScalarAveragedJBank432 [step] σout B.located.Ustar cutC s.L a keepJ
  let log:=actualOrdinaryCompressionLogPath s B cutC lo hi keepLog
  let uf:ℂ:=(actualStationaryMeasuredUf inc Rout:ℂ)
  actualStationaryPositiveScalarPath432 R J log Scl uf

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldStationaryUnitMoment432
