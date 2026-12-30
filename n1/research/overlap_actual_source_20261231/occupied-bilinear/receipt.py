from pathlib import Path
import hashlib,json,subprocess,os
here=Path(__file__).resolve().parent
project=(here/'../../step16-prep/owner/project').resolve()
repo=(here/'../../candidate').resolve()
ml=project/'.lake/packages/mathlib'
owner='6bd1efd2caecae8fc69281ea92b8634e07bde2ed'
rows=[]
for f in (here/'lib').rglob('*.olean'):
 if f.is_symlink():continue
 rel=f.relative_to(here/'lib').with_suffix('.lean')
 source=next(s for s in (here/'replay-src'/rel,project/rel,ml/rel) if s.exists())
 exact=project/rel
 hdrOnly=False
 if source.is_relative_to(here/'replay-src'):
  original=exact.read_text(); changed=source.read_text()
  origBody=original.split('\n\n',1)[1]; currentBody=changed.split('\n\n',1)[1]
  assert origBody==currentBody, f'body changed {rel}'
  hdrOnly=True
 b=source.read_bytes(); o=f.read_bytes()
 row={'module':str(rel.with_suffix('')).replace('/','.'),'source_sha256':hashlib.sha256(b).hexdigest(),'olean_sha256':hashlib.sha256(o).hexdigest(),'header_only':hdrOnly}
 if rel.parts[0]=='Paper':
  blob=subprocess.check_output(['git','-C',str(repo),'rev-parse',f'{owner}:formal/overlay/{rel}'],text=True).strip()
  localblob=subprocess.check_output(['git','hash-object',str(exact)],text=True).strip()
  assert localblob==blob, (rel,localblob,blob)
  row['owner_blob']=blob
 rows.append(row)
(here/'selected-module-receipts.json').write_text(json.dumps(sorted(rows,key=lambda r:r['module']),indent=2)+'\n')
print(f'{len(rows)} locally built modules, exact source+proof artifact hashes, owner body checks passed')
