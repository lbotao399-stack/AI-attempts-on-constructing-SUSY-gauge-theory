from pathlib import Path
from hashlib import sha256
import base64,json,tarfile,io
d=Path(__file__).resolve().parent
pins=json.loads((d/'pinned-sha256.json').read_text())
e=b''.join(p.read_bytes() for p in sorted(d.glob('directed.tgz.b64.*.txt')))
with tarfile.open(fileobj=io.BytesIO(base64.b64decode(e,validate=True)),mode='r:gz') as t:
 for m in t.getmembers():
  assert m.isfile() and m.name in pins and Path(m.name).name==m.name
  b=t.extractfile(m).read();assert sha256(b).hexdigest()==pins[m.name]
  (d/m.name).write_bytes(b)
for k,v in pins.items():assert sha256((d/k).read_bytes()).hexdigest()==v,k
print('all original inputs restored and authenticated',len(pins))
