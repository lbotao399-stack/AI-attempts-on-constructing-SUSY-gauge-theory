from pathlib import Path
import hashlib,json
root=Path(__file__).resolve().parent/'source-blocks'
mods=[
'ActualClosedAbelianGelfandRead',
'ActualCenterRegularAdd','ActualCenterCommonApprox','ActualCenterStrongLimit',
'ActualCenterRealReadNorm','ActualCenterReadCauchy','ActualCenterProjectionLimit',
'ActualCenterProjectionCentral','ActualCenterProjectionUnit','ActualCenterProjectionUnique',
'ActualCenterProjectionMass','ActualCenterProjectionMeet','ActualCenterProjectionAdd',
'ActualCenterStrongDense','ActualCenterProjectionFiniteUnion','ActualCenterProjectionUnion',
'ActualCenterRealLpDense','ActualCenterRealLpMap','ActualCenterRealLpMapLinear',
'ActualCenterSimpleDensity','ActualCenterComplexSimpleDensity',
'ActualCenterProjectionPVM','ActualCenterPVMFromClosedAbelian','ActualCommonCenterPVMExists']
imports=[]; blocks=[]
for m in mods:
 p=root/(m+'.lean')
 content=p.read_text().splitlines()
 imps=[s for s in content if s.startswith('import ')]
 for imp in imps:
  if imp.split()[1].removeprefix('XuGap.') not in mods and imp not in imports: imports.append(imp)
 body=[s for s in content if not s.startswith('import ')]
 blocks.append((m,p,body))
out=imports+['','set_option maxHeartbeats 1000000','']
mapping={}
for m,p,body in blocks:
 out.append('/- BEGIN original source: '+m+' -/')
 start=len(out)+1
 out+=body
 if 'noncomputable section' in body: out.append('end')
 stop=len(out)
 mapping[m]={'source_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'combined_first_line':start,'combined_last_line':stop}
 out+=['/- END original source: '+m+' -/','']
assert (root.parent/'ActualCommonCenterPVMCombined.lean').read_text() == '\n'.join(out)+'\n', 'combined source mismatch'
assert (root.parent/'ActualCommonCenterPVMCombined.map.json').read_text() == json.dumps(mapping,indent=2)+'\n', 'source map mismatch'
print(len(out), 'lines',len(imports),'external imports',len(mods),'source blocks')
