from pathlib import Path
import subprocess,sys,shutil,json
here=Path(__file__).resolve().parent
order=json.loads((here/'ORDER.json').read_text())
extra=['NativePairIndex','NativeTopOrientation','NativeLinkedWedge','NativeLinkedRaw','NativeOccupiedCoefficient','NativeCenteredPair']
items=[(m,here/'src'/'XuGap'/f'{m}.lean',here/'lib'/'XuGap'/f'{m}.olean') for m in order]
items += [(m,here/'src'/f'{m}.lean',here/'lib'/f'{m}.olean') for m in extra]
# Namespace overlay links only exact precompiled native4.32 U01 ports from
# the locked source-reference packet. Never modify them.
for f in (here/'../occupied-reference/lib/XuGap').glob('*.olean'):
 dest=here/'lib/XuGap'/f.name
 if not dest.exists():dest.symlink_to(f.resolve())
# Legacy proof bodies retain redundant simp arguments. Disable solely
# style linters so warning-as-error is meaningful without body churn.
flags=['-j1','--trust=0','-DwarningAsError=true','-Dlinter.unusedSimpArgs=false',
       '-Dlinter.unnecessarySeqFocus=false','-Dlinter.unusedSectionVars=false']
for m,src,out in items:
 if shutil.disk_usage(here).free < 850*1024*1024:print('STOP disk floor');sys.exit(2)
 print('===',m,flush=True)
 ret=subprocess.run([str(here/'lean-here.sh'),*flags,'-R',str(here/'src'),'-o',str(out),str(src)],timeout=180)
 if ret.returncode:sys.exit(ret.returncode)
print('EXIT=0')
