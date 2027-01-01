from pathlib import Path
import re, subprocess, os
r=Path(__file__).resolve().parent; a=r/'author-lane'; c=r/'packet20-CanonicalUsedHeldGaussianSectorMassFromGram-clean'; p=r/'cold2-lane/imports'
mapping={'OriginalActualSelectedGramWindowBinding851':'ActualOldNativeSelectedGramBindingUnified432','B7ActualOldOrdinaryNativeWindowCore432':'ActualOldNativeHeldTreeOneUnified432','OriginalActualGeneratedSeedGeometry851':'ActualOldNativeInnerOwnerExactCore432','OriginalActualFullIncidentNativeCombined432':'ActualOldNativeHeldTreeReadUnified432','OriginalActualNativeFaceSelectorBall851':'ActualOldNativeFaceBallCardUnified432','OriginalActualPhysicalRowPriceBinding851':'OriginalActualPhysicalRowInputCore851','Step05ActualFirstSelectedGramRowEnergy432':'Step05ActualFirstSelectedGramRowEnergyUnified432'}
# slices exact original theorem bodies; drop only already-installed declarations
slices={
'ActualOldNativeOriginalOutputFlatMatrix432':([(18,37)],['ActualOldAdjColorInverseVectorCore432']),
'ActualOldNativeSelectedStructuralRowZero432':([],['ActualOldNativeGeneratedSelectedRowRebound432']),
'ActualRegisteredPositiveFaceCore432':([(9,18)],[]),
'OriginalActualCenteredCellLabelCount851':([(16,59)],['OriginalActualCenteredCellDigitCore851']),
'OriginalActualReplicaParent851':([(19,30)],['ActualOldNativeCopyWeakFromCoarseBall432','ActualOldReplicaCoordAdvanceCore432']),
'OriginalActualReplicaPlaquette851':([(15,39),(57,59)],['ActualOldNativeFineCenterCore432','ActualOldNativeCopyWeakFromCoarseBall432']),
'OriginalActualReplicaStraight851':([(14,37)],['ActualOldNativeFineCenterStraightCore432']),
'OriginalActualRepairCompatiblePair851':([(19,39),(45,59)],['ActualOldNativeFineCenterCore432','ActualOldNativeFineCenterStraightCore432']),
'ActualOldNativeCenteredForestCore432':([(20,103)],['ActualOldNativeCenteredForestCoordinateCore432']),
}
env=dict(os.environ)
env['PATH']=str(r/'toolchain/bin')+':'+env['PATH']
env['LEAN_PATH']=':'.join(map(str,[a,c,p,r/'u13-weak-independent',r/'u13-independent',r/'T-direct',r/'dag',r/'ell-dag',r/'mathlib/.lake/build/lib/lean']+list((r/'mathlib/.lake/packages').glob('*/.lake/build/lib/lean'))))
seen={}
def rec(n):
 if n in seen:return seen[n]
 if n in mapping:return mapping[n]
 u=n.replace('432','Unified432')
 if (a/(u+'.olean')).exists() or (c/(u+'.olean')).exists():return u
 if any((d/(n+'.olean')).exists() for d in (a,c)):return n
 f=p/(n+'.lean')
 if not f.exists():return n
 name = n[:-3]+'Rebound'+n[-3:] if n.endswith(('432','851','948')) else n+'Rebound'
 seen[n]=name
 if (a/(name+'.olean')).exists():return name
 old=f.read_text().splitlines()
 cut,extra=slices.get(n,([],[]))
 lines=[]
 for i,line in enumerate(old,1):
  if any(lo<=i<=hi for lo,hi in cut):continue
  if line.startswith('import '):
   deps=[rec(k) for k in line.split()[1:]]
   lines.extend('import '+k for k in deps)
  else:lines.append(line)
 lines=['import '+x for x in extra]+lines
 (a/(name+'.lean')).write_text('\n'.join(lines)+'\n')
 log=a/'logs'/(name+'.lean.log')
 with open(log,'w') as out:
  proc=subprocess.run(['lean','-j1','--trust=0','-o',name+'.olean',name+'.lean'],cwd=a,env=env,stdout=out,stderr=subprocess.STDOUT)
 if proc.returncode:
  print('FAIL',name,flush=True); print(log.read_text()[-5000:]); raise SystemExit(1)
 print('PASS',name,flush=True)
 return name
rec('ActualOldNativeSelectedFloorFromOriginalFlat432')
rec('ActualOldNativeSelectedFloorFromSharedTablePhysicalSupport432')
rec('ActualOldNativeSelectedFineNumericDelta432')
rec('ActualOldNativeSelectedNoiseNumericDelta432')
rec('ActualOldProtectedDQCompleteReadZero432')
