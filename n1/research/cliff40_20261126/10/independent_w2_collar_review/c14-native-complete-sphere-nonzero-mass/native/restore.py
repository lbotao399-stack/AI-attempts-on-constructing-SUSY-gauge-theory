from pathlib import Path
import base64,gzip,hashlib,json
p=Path(__file__).resolve().parent
for f,z in json.loads((p/'reassembly.json').read_text()).items():
 b=gzip.decompress(base64.b64decode(b''.join((p/u).read_bytes() for u in z['parts']),validate=True))
 assert hashlib.sha256(b).hexdigest()==z['sha256']
 (p/f).write_bytes(b)
