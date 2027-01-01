import ActualOldStationaryScalarPairPhysicalRead432

/-! Actual selected old R/J averaged numerical path read,
same original complete pair and actual fixed t,h labels.
The old unit metric is the single-grid Wilson history.
Exact registration of the two based routes in the external
original RootRead definitions remains an explicit premise;
those definition sources have not been recovered here.
No invented decoder identity. Source-only. -/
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

theorem actualOldScalarSignedPulledRead432(h:ActualStationaryHChannel)(t:Paper.Lattice N):
    ∀e,(∀b∈(r∘actualStationaryHPositiveRead h t) e,agree b)→
      actualStationaryHPullField h t U e=actualStationaryHPullField h t V e:=by
  intro e he
  have H:=hr (actualStationaryHPositiveRead h t e) he
  simp [actualStationaryHPullField,H]

variable (inc:ActualStationaryAxisIncidence N)(B:ActualStationaryScalarTensor N)
variable (gaugeHs:List ActualOrdinaryHistoryStep)(σ:ℝ)
variable (cut:Paper.Lattice N)(stride:ℕ)(a:ℝ)
variable (keepR:Finset (ActualFirstStationaryScalarRootKey inc))
variable (keepJ:Finset (ActualFirstStationaryUnitRootKey N))

/-- True underlying complete pair loop queries of one original
H/translation label. Inclusion in the actual external RootRead
is required (not equality of all fields or complete scalar sums). -/
def actualOldScalarRHCompleteRead432(p:ActualStationaryScalarHKey inc keepR):List Read:=
  actualOldScalarMeasuredPairCompleteRead432 (r∘actualStationaryHPositiveRead p.2.1 p.1)
    inc p.2.2.val.1 p.2.2.val.2
def actualOldScalarJHCompleteRead432(p:ActualStationaryUnitHKey keepJ):List Read:=
  actualOldScalarUnitPairCompleteRead432 (r∘actualStationaryHPositiveRead p.2.1 p.1)
    p.2.2.val.1 p.2.2.val.2

def ActualOldScalarPairRootReadRegistration432:Prop:=
  (∀p:ActualStationaryScalarHKey inc keepR,∀b∈actualOldScalarRHCompleteRead432 r inc keepR p,
    b∈actualStationaryScalarHRead inc keepR r p)∧
  (∀p:ActualStationaryUnitHKey keepJ,∀b∈actualOldScalarJHCompleteRead432 r keepJ p,
    b∈actualStationaryUnitHRead keepJ r p)

theorem actualOldStationaryScalarAveragedRPhysicalRead432
    (hReg:ActualOldScalarPairRootReadRegistration432 r inc keepR keepJ)
    (i j:Slot N)(p:(actualStationaryScalarAveragedRBank inc B U cut stride a keepR).Path i j)
    (hp:∀b∈actualStationaryScalarHRead inc keepR r p.val,agree b):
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
  exact fun b hb=>hp b (hReg.1 k b hb)

theorem actualOldStationaryScalarAveragedJPhysicalRead432
    (hReg:ActualOldScalarPairRootReadRegistration432 r inc keepR keepJ)
    (i j:Slot N)(p:(actualOldStationaryScalarAveragedJBank432 gaugeHs σ U cut stride a keepJ).Path i j)
    (hp:∀b∈actualStationaryUnitHRead keepJ r p.val,agree b):
    (actualOldStationaryScalarAveragedJBank432 gaugeHs σ U cut stride a keepJ).coef i j p=
      (actualOldStationaryScalarAveragedJBank432 gaugeHs σ V cut stride a keepJ).coef i j p:=by
  let k:=p.val
  unfold actualOldStationaryScalarAveragedJBank432
  apply congrArg (_ * ·)
  apply actualOldScalarUnitPairPhysicalRead432
    (actualStationaryHPullField k.2.1 k.1 U) (actualStationaryHPullField k.2.1 k.1 V)
    (r∘actualStationaryHPositiveRead k.2.1 k.1)
    (actualOldScalarSignedPulledRead432 U V r hr k.2.1 k.1) gaugeHs σ
  exact fun b hb=>hp b (hReg.2 k b hb)

theorem actualOldStationaryScalarAveragedIPhysicalRead432
    (hReg:ActualOldScalarPairRootReadRegistration432 r inc keepR keepJ)
    (i j:Slot N)(p:(actualOldStationaryScalarAveragedI432 inc B gaugeHs σ U cut stride a keepR keepJ).Path i j)
    (hp:∀b∈actualOldStationaryScalarAveragedIReads432 inc B gaugeHs σ U cut stride a keepR keepJ r i j p,agree b):
    (actualOldStationaryScalarAveragedI432 inc B gaugeHs σ U cut stride a keepR keepJ).coef i j p=
      (actualOldStationaryScalarAveragedI432 inc B gaugeHs σ V cut stride a keepR keepJ).coef i j p:=by
  cases p with
  | inl p=>exact actualOldStationaryScalarAveragedRPhysicalRead432 U V r hr inc B cut stride a keepR keepJ hReg i j p hp
  | inr p=>
    apply congrArg (-(actualStationaryMeasuredUf inc B:ℂ)* ·)
    exact actualOldStationaryScalarAveragedJPhysicalRead432 U V r hr inc gaugeHs σ cut stride a keepR keepJ hReg i j p hp

end Step17Source.Occupied.Marked
