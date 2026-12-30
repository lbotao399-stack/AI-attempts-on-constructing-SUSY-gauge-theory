from pathlib import Path
import subprocess,sys,shutil,json
here=Path(__file__).resolve().parent
# Only explicit bounded modules. Dependencies not found in this list reuse checked owner modules.
order='''ActualU2ExteriorBerezin ActualU2ExteriorCAR ActualU2BerezinAnnihilation ActualU2PairParticleHole ActualU2LinearParticleHole ActualU2FieldExteriorRepresentation ActualU2WickNormalOrdering ActualU2ReferenceBra ActualU2ActualParticleHoleWick ActualU2FieldColumn ActualU2PhysicalTopFunctional ActualU2OccupiedWardOperators ActualU2OccupiedFunctionalWard ActualU2PairedTopRecursion ActualU2OccupiedWedgeAnnihilation ActualU2ExteriorDerivation ActualU2PairVacuumProduct ActualU2TopPairFactorRead ActualU2ExteriorGaussianExpansion ActualU2TopReferenceVacuum ActualU2TopVacuumWord ActualU2GaussianDifferential ActualU2GaussianExpWard ActualU2GaussianProductRead ActualU2GaussianIntegralRead ActualU2GaussianWardUniqueness ActualU2PairWardTransfer'''.split()
(here/'ORDER.json').write_text(json.dumps(order,indent=2)+'\n')
if len(sys.argv)>1: order=order[order.index(sys.argv[1]):]
for m in order:
 if shutil.disk_usage(here).free < 850*1024*1024: print('STOP disk floor');sys.exit(2)
 print(m,flush=True)
 src=here/'src'/'XuGap'/f'{m}.lean';out=here/'lib'/'XuGap'/f'{m}.olean'
 log=here/'logs'/f'{m}.log'
 with log.open('w') as f:
  ret=subprocess.run([str(here/'lean-here.sh'),'-j1','--trust=0','-R',str(here/'src'),'-o',str(out),str(src)],stdout=f,stderr=subprocess.STDOUT,timeout=100)
 if ret.returncode:
  print(log.read_text()[-10000:],flush=True);sys.exit(ret.returncode)
 print('EXIT0',flush=True)
