from pathlib import Path
from subprocess import check_output
root=Path('/tmp/ref-proof-jan02')
main='4bdfc2e66e84f2767eaf084ee90b821a5eedc810'
names=check_output(['git','-C',str(root),'ls-tree','-r','--name-only',main],text=True).splitlines()
folders=['ref-first-native-owner-geometry-jan02','ref-first-native-owner-certificate-jan02','ref-first-held-owner-caller-jan02','ref-first-measured-raw-branch-jan02','ref-first-native-derivative-alias-jan02','ref-first-actual-complete-held-caller-jan02']
sources={p.stem:p for d in folders for p in (Path('/workspace/shared')/d).glob('Actual*.lean') if '-donor' not in p.stem}
sources.update({p.stem:p for d in folders for p in (Path('/workspace/shared')/d).glob('Step*.lean')})
imports=set()
for s in sources.values():
  for l in s.read_text().splitlines():
    if l.startswith('import '):imports.add(l.split()[1])
for name in sorted(imports):
  if name in sources: status='candidate'
  elif name.startswith('Mathlib.'):status='mathlib'
  else:
    exact=[n for n in names if n.rsplit('/',1)[-1]==name+'.lean']
    draft=[n for n in names if n.rsplit('/',1)[-1].replace('Step05-','Step05',1).startswith(name+'-source-draft')]
    status=f'exact:{len(exact)} draft:{len(draft)}'
  print(name,status)
