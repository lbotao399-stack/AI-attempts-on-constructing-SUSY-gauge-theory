from pathlib import Path
import hashlib,re,csv
base=Path('..').resolve()
paths=[base/x for x in 'b1-resume/haar-donor b1-resume/affine-donor author-lane b7-lane/objects step05-lane/rebound-ell cold2-lane/imports u13-weak-independent u13-independent T-direct dag ell-dag author-port author-port/objects mathlib/.lake/build/lib/lean'.split()]
paths.extend(sorted((base/'mathlib/.lake/packages').glob('*/.lake/build/lib/lean')))
oldpins={}
with (base/'b1-resume/packet119/LOCAL-DEPS.tsv').open() as f:
 for row in csv.DictReader(f,delimiter='\t'):oldpins[row['module']]=row
out=Path('packet130');out.mkdir(exist_ok=True)
seen=set();local=[];external=[];missing=[]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def rel(p):return str(p.relative_to(base))
def visit(m):
 if m in seen:return
 seen.add(m)
 obj=next((x/(m.replace('.','/')+'.olean') for x in paths if (x/(m.replace('.','/')+'.olean')).exists()),None)
 if obj is None:missing.append((m,'object'));return
 if str(obj).startswith(str(base/'mathlib')):external.append((m,rel(obj)));return
 source=obj.with_suffix('.lean');mode='adjacent'
 if not source.exists():
  pin=oldpins.get(m)
  if pin and (base/pin['source_reference_path']).exists(): source=base/pin['source_reference_path'];mode='prior-source-ref'
  else:
   source=next((x/(m+'.lean') for x in [base/'b1-resume',base/'author-port',base/'author-lane',base/'b7-lane/src',base/'step05-lane/rebound-ell',base/'cold2-lane/imports',base/'u13-weak-independent',base/'u13-independent',base/'T-direct',base/'dag',base/'ell-dag'] if (x/(m+'.lean')).exists()),None);mode='source-ref'
 if source is None or not source.exists():missing.append((m,'source-ref'));local.append((m,rel(obj),'', '',sha(obj),'absent'));return
 local.append((m,rel(obj),rel(source),sha(source),sha(obj),mode))
 for line in source.read_text().splitlines():
  if line.startswith('import '):
   for dep in line.split()[1:]:visit(dep)
visit('ActualOldNativeAllChannelCanonicalAffineSourceAndFloorFromSectorBadCoherent432')
with (out/'LOCAL-DEPS.tsv').open('w') as f:
 w=csv.writer(f,delimiter='\t');w.writerow(['module','chosen_object_path','source_reference_path','source_ref_sha256','chosen_object_sha256','source_mode']);w.writerows(sorted(local))
(out/'EXTERNAL-IMPORTS.txt').write_text('\n'.join('\t'.join(x) for x in sorted(external))+'\n')
(out/'MISSING-IMPORTS.txt').write_text('\n'.join('\t'.join(x) for x in sorted(missing))+'\n')
print(len(local),len(external),len(missing),missing)
