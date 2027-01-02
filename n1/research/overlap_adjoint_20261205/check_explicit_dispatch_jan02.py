from pathlib import Path
p=Path(__file__).resolve().parent
source=(p/'ActualExplicitCorrectedDirectProvenanceJan02.lean').read_text()
old=(p/'ActualExplicitSelectedScalarBankJan02.lean').read_text()
read=(p/'ActualExplicitMeasuredSymmetricReadJan02.lean').read_text()
region=(p/'ActualExplicitFixedSymmetricRegionJan02.lean').read_text()
checks=[]
def chk(a,b):assert a in b,a;checks.append(a)
def no(a,b):assert a not in b,a;checks.append('absent:'+a)
for a in ['actualExplicitMeasuredMaskedBank m prior','actualExplicitMeasuredSymmetricWickRead m prior','actualExplicitMeasuredSymmetricGraphRead m prior','actualExplicitMeasuredSymmetricContourRead m prior','actualExplicitMeasuredSymmetricTrialFlatRead m prior','actualExplicitMeasuredSymmetricTrialPairSquare m prior','measuredScalarRout2 m prior (some priorScalar)','explicitPositiveScalarBank C.a C.spinStep C.cutC','regionalClosedScalarBank Rin','actualExplicitFixedSymmetricSelectedRegionWords m prior','actualOldChronologicalOneUsedChartTotal432 S V T v','A.w A.rows Sraw Zreads','hPriorMetric','hBranchRaw','hOwnerPacket','hOptPacket','hPriorPacket','actualOldReverseLocalOwnerScalarWeight432 OG OV OwnersΓ β Ratio Base']:
    chk(a,source)
for a in ['m.incIn','m.incOut','m.Rin','m.Rout','priorActualMeasuredStationary m','outgoingActualMeasuredStationary m','actualMeasuredSymmetricWickRead m','actualRegionalClosedScalarBank C.spinStep','actualFixedSymmetricSelectedRegionWords m']:
    no(a,source)
for a in ['actualFirstStationaryScalarRootSlot cut u','actualOldStationaryScalarAveragedJBank432','actualStationaryUnitHRead','actualOldHybridSignReadMap432 rF rVs query regionOf stage','actualOrdinaryScalarToParent','(I j.val).coef i k p-(I (j.val+1)).coef i k p','actualStationaryPositiveScalarPath432 R J Log Scl (candidateUf Rout:ℂ)','scalePath (-1) Iin']:
    chk(a,old)
for a in ['explicitIncomingBankRead Y Y\' rY D.compatible prior','explicitGraphBankRead Us Us\' rC D.coarse (generatedOut T prior)','actualCorrectedSymTrialFlatResolventShapeSquareJan02']:
    chk(a,read)
for a in ['explicitIncomingBank prior C.spinStep','actualOldHistorySymmetricProjectionBank432 C.spinHs','actualOldResolvedColorChartPath432','actualExplicitFixedSymmetricSelectedRegionWords','actualOldDressedRegionWord432']:
    chk(a,region)
print('PASS',len(checks),'literal source wiring assertions; source only, no Lean/analytic proof')
