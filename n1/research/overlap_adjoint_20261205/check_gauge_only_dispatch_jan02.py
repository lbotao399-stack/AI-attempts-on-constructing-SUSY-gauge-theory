from pathlib import Path
p=Path(__file__).resolve().parent
carrier=(p/'ActualExplicitClassicalGaugeCarrierJan02.lean').read_text()
scl=(p/'ActualExplicitOutputRawUnitSclJan02.lean').read_text()
owner=(p/'ActualExplicitGaugeOwnerOptionalJan02.lean').read_text()
reads=(p/'ActualExplicitGaugeSixNestedReadsJan02.lean').read_text()
direct=(p/'ActualExplicitGaugeOnlyDirectProvenanceJan02.lean').read_text()
checks=[]
def has(a,b):assert a in b,a;checks.append(a)
def absent(a,b):assert a not in b,a;checks.append('absent:'+a)
for a in ['history_eq','priorC3_eq','topRow_eq','rowChain','P.before++[','actualOldOrdinaryForestTreeMask432']:
    has(a,carrier)
for a in ['S.topRow S.topMeshes','S.appendStage meshes','actualExplicitSclLegacyValue_eq','actualExplicitSclLegacyRoot_eq','actualExplicitSclLegacyReads_eq','1/384','actualOldNativeEllPair432 Fc','actualOrdinarySclC3Kept432','actualOrdinarySclC4Kept432']:
    has(a,scl)
for a in ['registeredOrdinaryInput','actualOldOrdinarySignedNativeField432 M C.cutC Qcopy h','actualOldReverseSignedChartOwnerGeometry432','actualOldReverseHeldWeightedOwnerValues432 A Moving','actualOldEmptySeedSites432','actualFirstPhysicalDeterminantNegativeLog432 Gram Flat Win Win','actualOldOptionalDefaultValue432 OG OV','actualOldOneUsedRatioMayer432 A','selectedScalarExponent short (good2','(hard2 q z) (out2 q z) 1','(hard3 q z) (out3 q z) β','(hard4 q z) (out4 q z) β','-β*(1/384:ℂ)','β*(1/384:ℂ)']:
    has(a,owner)
variants=['default','rawShort','meanShort','determinant','haar','fineTail','coarseTail','loopC2','classicalC3','classicalC4','ratio']
for a in variants:
    has('| .'+a,owner);has('| .'+a,reads)
for a in ['rawBondCompleteReads432 G','actualOldDetCovarianceNestedColumns432','actualOldRatioFullNestedColumns432','actualOldDetFlatStructuralColumns432','actualOldAffinePaddedColumnFullCurrent432','originalFullMandatoryQueries851','originalFullFrozenFor851','actualOldCurrentReadPacketUnion432 (extra p) (CoreReads p)']:
    has(a,reads)
for a in ['ActualExplicitClassicalGaugeCarrierJan02','actualExplicitGaugeUsedJan02 S.template','actualExplicitGaugeChartWithCopyQJan02 S.template','unused y hy Qcopy','actualExplicitOutputSclSelectedPathJan02','explicitCurrentOptionalValue','actualExplicitCurrentOptionalFullReadPacketFromSixNestedJan02','actualExplicitCurrentMandatoryOwnerReadPacketFromSixNestedJan02','hBranchRaw','hPriorPacket','hOwnerPacket','hOptPacket','A.w A.rows Sraw Zreads']:
    has(a,direct)
for b in (direct,reads,owner):
    for a in ['S.source.measured','ActualOldWilsonMeasuredSharedRowState432','actualOldChronologicalOneUsedChartTotal432','actualOldCurrentGaugeOptionalValueTotal432','actualOldOptionalDetEligibleTotal432']:
        absent(a,b)
print('PASS',len(checks),'literal gauge-only source wiring assertions; no numerical native replay')
