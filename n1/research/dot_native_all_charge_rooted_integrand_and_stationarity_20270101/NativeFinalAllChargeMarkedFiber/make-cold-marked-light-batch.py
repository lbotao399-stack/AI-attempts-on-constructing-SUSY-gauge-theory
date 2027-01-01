from pathlib import Path
import re
core=['ActualPortMarkedKernelShift432','ActualPortMarkedKernelDegrees432','ActualPortMarkedConjugateRank432','ActualPortMarkedLambdaEmbedding432','ActualPortMarkedShiftSourceMap432','ActualPortMarkedPhysicalChargeBlocks432','ActualPortMarkedFilledConjugate432','ActualPortMarkedCCRows432','ActualPortMarkedReaderTransform432','ActualPortMarkedFiniteCollapse432','ActualPortMarkedTermDegrees432']
hoist=['ActualPortMarkedHoistWord432','ActualPortMarkedHoistPair432','ActualPortMarkedLambdaRankHoist432','ActualPortMarkedIntegerGrade432','ActualPortMarkedUpperSpectator432','ActualPortMarkedUpperHom432','ActualPortMarkedNativeReaderBasis432']
final=['ActualPortMarkedLiteralCollapse432','ActualPortMarkedChargeBound432','ActualPortMarkedReducedRead432','ActualPortMarkedExpandFinite432','ActualPortMarkedNativeFiber432','ActualPortMarkedRawBeam432','ActualPortMarkedNativeCharge432','ActualPortMarkedAllChargeBeam432','ActualPortMarkedComplexWords432']
def make(mods,dest):
 imports=set();bodies=[]
 for m in mods:
  s=Path(m+'.lean').read_text();body=[]
  for line in s.splitlines():
   if line.startswith('import '):
    k=line.split()[1]
    if k in mods:continue
    if k in core:k='ActualPortMarkedAuxCore432'
    if k in hoist:k='ActualPortMarkedHoistCore432'
    imports.add(k)
   else:body.append(line)
  bodies.append(f'\n/-! Exact body from {m}.lean; imports merged/rebound only. -/\n'+'\n'.join(body)+'\nset_option autoImplicit true\n')
 Path(dest+'.lean').write_text('\n'.join('import '+x for x in sorted(imports))+'\n'+'\n'.join(bodies))
make(hoist,'ActualPortMarkedHoistCore432')
make(final,'ActualPortMarkedFinalCore432')
