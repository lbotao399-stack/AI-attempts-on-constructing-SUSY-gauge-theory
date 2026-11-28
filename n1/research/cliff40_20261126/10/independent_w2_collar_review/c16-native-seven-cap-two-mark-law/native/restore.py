from pathlib import Path
import json,gzip,base64,hashlib
root=Path(__file__).resolve().parent
for n,v in json.loads((root/'reassembly.json').read_text()).items():
 p=root/n
 b=gzip.decompress(base64.b64decode(b''.join((root/f).read_bytes() for f in v['parts']),validate=True))
 assert hashlib.sha256(b).hexdigest()==v['sha256']
 p.write_bytes(b)
print('byte-identical archived dependencies restored')
