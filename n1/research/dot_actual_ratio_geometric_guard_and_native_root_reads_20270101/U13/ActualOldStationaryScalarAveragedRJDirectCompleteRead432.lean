import ActualOldStationaryScalarAveragedRJRead432

/-! Same literal old R/J per-path numerical coefficients.
Use the actual pair-loop complete read directly, independent of
whether the previous external RootRead decoder contained it.
This does NOT assert equality of old declared support with
this full read; the caller can union these exact queries with
the unchanged original list BEFORE selected graph construction.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948
open scoped BigOperators Matrix
noncomputable section
variable {N:ℕ+}{Read:Type}{agree:Read→Prop}
variable (U V:Paper.GaugeField N)
variable (r:ActualStationaryLink N→List Read)
variable (hr:∀e,(∀b∈r e,agree b)→U e=V e)
variable (inc:ActualStationaryAxisIncidence N)(B:ActualStationaryScalarTensor N)
variable (gaugeHs:List ActualOrdinaryHistoryStep)(σ:ℝ)
variable (cut:Paper.Lattice N)(stride:ℕ)(a:ℝ)
variable (keepR:Finset (ActualFirstStationaryScalarRootKey inc))
variable (keepJ:Finset (ActualFirstStationaryUnitRootKey N))

theorem actualOldStationaryScalarAveragedRDirectRead432
    (i j:Slot N)(p:(actualStationaryScalarAveragedRBank inc B U cut stride a keepR).Path i j)
    (hp:∀b∈actualOldScalarRHCompleteRead432 r inc keepR p.val,agree b):
    (actualStationaryScalarAveragedRBank inc B U cut stride a keepR).coef i j p=
      (actualStationaryScalarAveragedRBank inc B V cut stride a keepR).coef i j p:=by
  let k:=p.val
  unfold actualStationaryScalarAveragedRBank
  apply congrArg (_ * ·)
  apply actualOldScalarMeasuredPairPhysicalRead432
    (actualStationaryHPullField k.2.1 k.1 U) (actualStationaryHPullField k.2.1 k.1 V)
    (r∘actualStationaryHPositiveRead k.2.1 k.1)
    (actualOldScalarSignedPulledRead432 U V r hr k.2.1 k.1)
    inc (actualStationaryScalarColorReality B)
  exact hp

theorem actualOldStationaryScalarAveragedJDirectRead432
    (i j:Slot N)(p:(actualStationaryScalarAveragedJBank432 gaugeHs σ U cut stride a keepJ).Path i j)
    (hp:∀b∈actualOldScalarJHCompleteRead432 r keepJ p.val,agree b):
    (actualStationaryScalarAveragedJBank432 gaugeHs σ U cut stride a keepJ).coef i j p=
      (actualStationaryScalarAveragedJBank432 gaugeHs σ V cut stride a keepJ).coef i j p:=by
  let k:=p.val
  unfold actualStationaryScalarAveragedJBank432
  apply congrArg (_ * ·)
  apply actualOldScalarUnitPairPhysicalRead432
    (actualStationaryHPullField k.2.1 k.1 U) (actualStationaryHPullField k.2.1 k.1 V)
    (r∘actualStationaryHPositiveRead k.2.1 k.1)
    (actualOldScalarSignedPulledRead432 U V r hr k.2.1 k.1) gaugeHs σ
  exact hp

/-- Exact added read list of one existing I=R−uf J path.
The chosen finite path label, coefficient, sign, root and old
read roster are not altered. -/
def actualOldStationaryScalarAveragedIDirectReads432
    (i j:Slot N)(p:(actualStationaryScalarAveragedI432 inc B gaugeHs σ U cut stride a keepR keepJ).Path i j):
    List Read:=
  match p with
  | .inl q=>actualOldScalarRHCompleteRead432 r inc keepR q.val
  | .inr q=>actualOldScalarJHCompleteRead432 r keepJ q.val

theorem actualOldStationaryScalarAveragedIDirectRead432
    (i j:Slot N)(p:(actualStationaryScalarAveragedI432 inc B gaugeHs σ U cut stride a keepR keepJ).Path i j)
    (hp:∀b∈actualOldStationaryScalarAveragedIDirectReads432 U r inc B gaugeHs σ cut stride a keepR keepJ i j p,agree b):
    (actualStationaryScalarAveragedI432 inc B gaugeHs σ U cut stride a keepR keepJ).coef i j p=
      (actualStationaryScalarAveragedI432 inc B gaugeHs σ V cut stride a keepR keepJ).coef i j p:=by
  cases p with
  | inl p=>exact actualOldStationaryScalarAveragedRDirectRead432 U V r hr inc B cut stride a keepR i j p hp
  | inr p=>
    apply congrArg (-(actualStationaryMeasuredUf inc B:ℂ)* ·)
    exact actualOldStationaryScalarAveragedJDirectRead432 U V r hr inc gaugeHs σ cut stride a keepJ i j p hp

end Step17Source.Occupied.Marked
