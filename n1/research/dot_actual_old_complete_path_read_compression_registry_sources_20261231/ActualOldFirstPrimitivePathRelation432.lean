import ActualCompressionPathReadAgreement432
import ActualOldVariableMPrimitiveReadAgreement432
import ActualOldBareCutBlockReadAgreement432

/-! Same actual physical primitive callbacks, lifted directly into
the actual full path relation. No premise on an entire matrix
entry after summation. Exact fixed-width and fixed-order source. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
noncomputable section
variable {N M:ℕ+}{Read:Type}{agree:Read→Prop}
variable (U V:Paper.GaugeField N)(cut:Paper.Lattice N)
variable (r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)
variable (hr:∀e,(∀b∈r e,agree b)→U e=V e)

theorem actualReadFlatMapImp432 (p:List (Paper.Lattice N×Fin 4))
    (h:∀b∈p.flatMap r,agree b):∀e∈p,U e=V e:=by
  intro e he
  apply hr
  intro b hb
  exact h b (List.mem_flatMap.mpr ⟨e,he,hb⟩)

def actualFirstVariableSmoothReadAgreement432(L m:ℕ):
    ActualCountablePathReadAgreement432
      (actualFirstVariableSmoothColorColumnBank (M:=M) L m U cut r stride a)
      (actualFirstVariableSmoothColorColumnBank L m V cut r stride a) agree where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl
  coefficient i j p hp:=actualFirstVariableSmoothCoeffReads432 L m U V cut r stride a i j p
    (actualReadFlatMapImp432 U V r hr _ hp)

def actualFirstVariableBandTransportReadAgreement432(W m:ℕ)(hW:0<W):
    ActualCountablePathReadAgreement432
      (actualFirstVariableBandColorTransportBank W hW m U cut r stride a)
      (actualFirstVariableBandColorTransportBank W hW m V cut r stride a) agree where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl
  coefficient i j p hp:=actualFirstVariableBandBlockReads432 W m hW U V cut i j p
    (actualReadFlatMapImp432 U V r hr _ hp)

def actualFirstVariableBandErrorReadAgreement432(W m:ℕ)(hW:0<W)(η K:ℝ):
    ActualCountablePathReadAgreement432
      (actualFirstVariableBandColorErrorBank W hW m U cut η K r stride a)
      (actualFirstVariableBandColorErrorBank W hW m V cut η K r stride a) agree where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl
  coefficient i j p hp:=actualFirstVariableBandErrorReads432 W m hW U V cut η K i j p
    (actualReadFlatMapImp432 U V r hr _ hp)

open ActualCountablePathReadAgreement432

def actualFirstVariableBandProjectionReadAgreement432(W m:ℕ)(hW:0<W)(η K:ℝ):
    ActualCountablePathReadAgreement432
      (actualFirstVariableBandColorProjectionBank W hW m U cut η K r stride a)
      (actualFirstVariableBandColorProjectionBank W hW m V cut η K r stride a) agree:=
  ((refl ActualCountableColorPath.one).add
    ((actualFirstVariableBandTransportReadAgreement432 U V cut r stride a hr W m hW).mul
      (series actualBandBinomialCoefficient
        (fun j=>(actualFirstVariableBandErrorReadAgreement432 U V cut r stride a hr W m hW η K).pow j)))).scale (1/2)

def actualFirstVariableCorrectorReadAgreement432(L m:ℕ)(hL:0<L)(ζ:ℂ):
    ActualCountablePathReadAgreement432
      (actualFirstVariableCompressionCorrectorBank (M:=M) L m hL ζ U cut r a)
      (actualFirstVariableCompressionCorrectorBank L m hL ζ V cut r a) agree where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl
  coefficient i j p hp:=actualFirstVariableCorrectorReads432 L m hL ζ U V cut r a i j p
    (actualReadFlatMapImp432 U V r hr _ hp)

def actualFirstVariableParticleReadAgreement432(L m:ℕ)(hL:0<L):
    ActualCountablePathReadAgreement432
      (actualFirstVariableFreeParticleEndBank (M:=M) L m hL U cut r a)
      (actualFirstVariableFreeParticleEndBank L m hL V cut r a) agree where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl
  coefficient i j p hp:=actualFirstVariableParticleEndReads432 L m hL U V cut r a i j p
    (actualReadFlatMapImp432 U V r hr _ hp)

def actualFirstVariableHoleReadAgreement432(L m:ℕ)(hL:0<L):
    ActualCountablePathReadAgreement432
      (actualFirstVariableFreeHoleEndBank (M:=M) L m hL U cut r a)
      (actualFirstVariableFreeHoleEndBank L m hL V cut r a) agree where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl
  coefficient i j p hp:=actualFirstVariableHoleEndReads432 L m hL U V cut r a i j p
    (actualReadFlatMapImp432 U V r hr _ hp)

def actualOldBareColorBlockReadAgreement432
    (A:Paper.GaugeField N→Paper.FieldOp N)(rad:ℕ)
    (hA:YM.CF.Lat.Strict A rad):
    ActualCountablePathReadAgreement432
      (actualBarePhysicalBlockBank (A U) rad r stride a)
      (actualBarePhysicalBlockBank (A V) rad r stride a) agree where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl
  coefficient i j p hp:=by
    cases p
    exact actualOldBareBlockReadAgreement432 A rad hA U V r stride a i j
      (actualReadFlatMapImp432 U V r hr _ hp)

def actualOldBareColorProjectionReadAgreement432:
    ActualCountablePathReadAgreement432
      (actualBareInitialCutColorProjectionBank cut U r stride a)
      (actualBareInitialCutColorProjectionBank cut V r stride a) agree:=by
  let k:=actualBareSignBlockLength
  let H:=actualOldBareColorBlockReadAgreement432 U V r stride a hr
    (actualBareCutH cut) 1 (actualOldBareCutHStrict432 cut)
  let T:=actualOldBareColorBlockReadAgreement432 U V r stride a hr
    (actualBareCutSlack cut) 2 (actualOldBareCutSlackStrict432 cut)
  let D:=actualOldBareColorBlockReadAgreement432 U V r stride a hr
    (fun W=>actualBareCutCappedPower cut W k) (2*k) (by
      simpa [mul_comm] using actualOldBareCutCappedStrict432 cut k)
  unfold actualBareInitialCutColorProjectionBank
  apply scale (1/2)
  apply add (refl _)
  apply scale (1/16)
  apply mul H
  apply series
  intro j
  apply series
  intro r0
  by_cases h:r0<k
  · simpa [k,h] using (D.pow j).mul (T.pow r0)
  · simpa [k,h] using (refl ActualCountableColorPath.zero :
      ActualCountablePathReadAgreement432
        (ActualCountableColorPath.zero :ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
        ActualCountableColorPath.zero agree)

end
end Step17Source.Occupied.Marked
