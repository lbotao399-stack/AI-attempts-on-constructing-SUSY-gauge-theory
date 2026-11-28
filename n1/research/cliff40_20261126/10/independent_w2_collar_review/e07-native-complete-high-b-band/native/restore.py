from pathlib import Path
import io,tarfile,base64
from hashlib import sha256
p=Path(__file__).resolve().parent
f=p/'FIFTH-SPIN2-OUTER-B-HIGHMASS-COMPLETE-SHA256SUMS.txt'
pins={n:h for h,n in (l.split() for l in f.read_text().splitlines())}
b=base64.b64decode(b''.join(q.read_bytes() for q in sorted(p.glob('highmass.tgz.b64.*.txt'))),validate=True)
seen=set()
with tarfile.open(fileobj=io.BytesIO(b),mode='r:gz') as t:
 for m in t.getmembers():
  assert m.isfile() and m.name in pins and Path(m.name).name==m.name and m.name not in seen
  raw=t.extractfile(m).read()
  assert sha256(raw).hexdigest()==pins[m.name]
  (p/m.name).write_bytes(raw);seen.add(m.name)
assert seen==set(pins)
print(len(seen),'exact original files restored and verified')
