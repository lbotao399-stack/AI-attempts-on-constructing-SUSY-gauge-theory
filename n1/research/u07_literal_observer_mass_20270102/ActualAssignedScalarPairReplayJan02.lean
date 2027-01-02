import ActualExplicitSelectedScalarRootRebindJan02

/-! Actual selected scalar R/J and incoming/regional I path
replay on their complete original physical read lists. The
explicit canonical R bank uses its literal new loop occurrence
labels; J uses the original declared complete pair read
appended in explicitJReads. No nominal legacy alias needed. -/
namespace Step17Source.Occupied.ExplicitSelectedScalarRootRebindJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ActualExplicitCanonicalScalarBankJan02
open Paper.ActualAuthorGeneratedExteriorRead432 OriginalActualCompletePathMatrix948
noncomputable section
variable {N:ℕ+}{Read:Type}{agree:Read→Prop}
variable (U V:Paper.GaugeField N)(r:ActualStationaryLink N→List Read)
variable (h:∀e,(∀b∈r e,agree b)→U e=V e)
variable (B:ActualStationaryScalarTensor N)
theorem actualExplicitScalarPairReplayJan02(u:Paper.Lattice N)(p:ScalarOccurrenceKey u)
    (hr:∀b∈scalarPairReads r u p,agree b):
    scalarPairValue B U u p=scalarPairValue B V u p:=by
  classical
  unfold scalarPairValue
  apply Finset.sum_congr rfl
  intro cs _
  apply congrArg (explicitScalarColorReality B u p.1 cs * ·)
  apply Finset.prod_congr rfl
  intro q _
  have he:=actualOccupiedPaperTransportReads432 U V u (scalarOccurrence p q).route
    (actualReadFlatMapImp432 U V r h _ (by
      intro b hb
      apply hr b
      unfold scalarPairReads
      obtain ⟨e,he,hb'⟩:=List.mem_flatMap.mp hb
      exact List.mem_flatMap.mpr ⟨e,List.mem_flatten.mpr
        ⟨_,List.mem_ofFn.mpr ⟨q,rfl⟩,he⟩,hb'⟩))
  rw [he]

theorem actualExplicitAveragedPairReplayJan02(x:Paper.Lattice N)(p:AveragedScalarKey x)
    (hr:∀b∈averagedScalarPairReads r x p,agree b):
    averagedScalarPairValue B U x p=averagedScalarPairValue B V x p:=by
  unfold averagedScalarPairValue
  rw [actualExplicitScalarPairReplayJan02
    (actualStationaryHPullField p.2.1 p.1 U) (actualStationaryHPullField p.2.1 p.1 V)
    (r∘actualStationaryHPositiveRead p.2.1 p.1)
    (actualOldScalarSignedPulledRead432 U V r h p.2.1 p.1) B
    (actualStationaryHSpatialInv p.2.1 p.1 x) p.2.2 hr]

variable (keepR:Finset (ScalarRootKey N))(keepJ:Finset (UnitRootKey N))
variable (cut:Paper.Lattice N)(stride:ℕ)(a:ℝ)
variable (gaugeHs:List ActualOrdinaryHistoryStep)(σ:ℝ)

theorem actualExplicitRScalarCoeffReplayJan02(i j:Slot N)
    (p:(explicitRBank B U keepR cut stride a).Path i j)
    (hr:∀b∈explicitRReads B U r keepR cut stride a i j p,agree b):
    (explicitRBank B U keepR cut stride a).coef i j p=
      (explicitRBank B V keepR cut stride a).coef i j p:=
  actualExplicitAveragedPairReplayJan02 U V r h B p.val.val.1 p.val.val.2 hr

theorem actualExplicitJScalarCoeffReplayJan02(i j:Slot N)
    (p:(explicitJBank U keepJ cut stride a gaugeHs σ).Path i j)
    (hr:∀b∈explicitJReads U r keepJ cut stride a gaugeHs σ i j p,agree b):
    (explicitJBank U keepJ cut stride a gaugeHs σ).coef i j p=
      (explicitJBank V keepJ cut stride a gaugeHs σ).coef i j p:=by
  unfold explicitJBank
  apply congrArg (_ * ·)
  let k:=p.val
  apply actualOldScalarUnitPairPhysicalRead432
    (actualStationaryHPullField k.2.1 k.1 U)
    (actualStationaryHPullField k.2.1 k.1 V)
    (r∘actualStationaryHPositiveRead k.2.1 k.1)
    (actualOldScalarSignedPulledRead432 U V r h k.2.1 k.1)
    gaugeHs σ k.2.2.val.1 k.2.2.val.2
  intro b hb
  exact hr b (List.mem_append.mpr (Or.inr hb))

theorem actualExplicitIScalarCoeffReplayJan02(i j:Slot N)
    (p:(explicitIBank B U keepR keepJ cut stride a gaugeHs σ).Path i j)
    (hr:∀b∈explicitIReads B U r keepR keepJ cut stride a gaugeHs σ i j p,agree b):
    (explicitIBank B U keepR keepJ cut stride a gaugeHs σ).coef i j p=
      (explicitIBank B V keepR keepJ cut stride a gaugeHs σ).coef i j p:=by
  cases p with
  | inl p=>exact actualExplicitRScalarCoeffReplayJan02 U V r h B keepR cut stride a i j p hr
  | inr p=>
    unfold explicitIBank
    apply congrArg (-(candidateUf B:ℂ)* ·)
    exact actualExplicitJScalarCoeffReplayJan02 U V r h keepJ cut stride a gaugeHs σ i j p hr

section Regional
variable {M:ℕ+}{q:ℕ}
variable (s:ActualSmoothOccupiedStep)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
variable (F F' Vstar Vstar':Paper.GaugeField N)
variable (regionOf:ActualMidStoredLink432 N→Option (Fin q))
variable (rF rVs query:ActualStationaryLink N→List Read)
variable (hf:∀e,(∀b∈rF e,agree b)→F e=F' e)
variable (hv:∀e,(∀b∈rVs e,agree b)→Vstar e=Vstar' e)
local notation "c" => (fun _=>(((s.L-1)/2:ℕ):ZMod N.val))
local notation "rag" stage=>actualOldHybridSignReadMap432 rF rVs query regionOf stage
local notation "u" stage=>fun e:ActualStationaryLink N=>
  actualHybridMidField432 F Vstar regionOf stage (e.1+c,e.2)
local notation "v" stage=>fun e:ActualStationaryLink N=>
  actualHybridMidField432 F' Vstar' regionOf stage (e.1+c,e.2)
local notation "r0" stage=>fun e:ActualStationaryLink N=>rag stage (e.1+c,e.2)
theorem actualRegionalOldOwnFieldReplayJan02(stage:ℕ)(e:ActualStationaryLink N)
    (he:∀b∈r0 stage e,agree b):
    u stage e=v stage e:=by
  unfold actualOldHybridSignReadMap432 at he
  unfold actualHybridMidField432
  cases hx:regionOf (e.1+c,e.2) with
  | none=>simp only [hx] at he ⊢
          exact hf _ (fun b hb=>he b (by simp [hb]))
  | some j=>
    by_cases hj:j.val<stage
    · simp only [hx,hj,if_true] at he ⊢
      exact hv _ (fun b hb=>he b (by simp [hb]))
    · simp only [hx,hj,if_false] at he ⊢
      exact hf _ (fun b hb=>he b (by simp [hb]))

/-- One actual regional scalar coefficient: same original finite
parent, same path at both endpoint stages. Both stages' complete
reads are used before taking the signed older-minus-newer term. -/
theorem actualRegionalScalarCoeffReplayJan02(i k:Slot M)
    (p:(regionalClosedScalarBank B keepR keepJ a gaugeHs σ s cutF cutC F Vstar regionOf).Path i k)
    (hr:∀b∈regionalClosedScalarReads B keepR keepJ a gaugeHs σ s cutF cutC
      F Vstar regionOf rF rVs query i k p,agree b):
    (regionalClosedScalarBank B keepR keepJ a gaugeHs σ s cutF cutC F Vstar regionOf).coef i k p=
      (regionalClosedScalarBank B keepR keepJ a gaugeHs σ s cutF cutC F' Vstar' regionOf).coef i k p:=by
  unfold regionalClosedScalarReads regionalFineReads at hr
  unfold regionalClosedScalarBank regionalParentDifference explicitScalarParentBank regionalFineDifference
  apply congrArg₂ (·-·)
  · exact actualExplicitIScalarCoeffReplayJan02 (u p.1.val) (v p.1.val) (r0 p.1.val)
      (actualRegionalOldOwnFieldReplayJan02 s F F' Vstar Vstar' regionOf rF rVs query hf hv p.1.val)
      B keepR keepJ cutF 1 a gaugeHs σ _ _ p.2.2
      (fun b hb=>hr b (List.mem_append.mpr (Or.inl hb)))
  · exact actualExplicitIScalarCoeffReplayJan02 (u (p.1.val+1)) (v (p.1.val+1)) (r0 (p.1.val+1))
      (actualRegionalOldOwnFieldReplayJan02 s F F' Vstar Vstar' regionOf rF rVs query hf hv (p.1.val+1))
      B keepR keepJ cutF 1 a gaugeHs σ _ _ p.2.2
      (fun b hb=>hr b (List.mem_append.mpr (Or.inr hb)))
end Regional

end
end Step17Source.Occupied.ExplicitSelectedScalarRootRebindJan02
