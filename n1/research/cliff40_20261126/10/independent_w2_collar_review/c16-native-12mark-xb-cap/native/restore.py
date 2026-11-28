from pathlib import Path
from hashlib import sha256
import base64,gzip,json
P=Path(__file__).resolve().parent
for path,s in json.loads((P/'restore-map.json').read_text()).items():
 b=b''.join((P/x).read_bytes()for x in s['parts'])
 if s['codec']=='gzip-b64':b=gzip.decompress(base64.b64decode(b,validate=True))
 assert sha256(b).hexdigest()==s['sha']
 (P/path).write_bytes(b)
