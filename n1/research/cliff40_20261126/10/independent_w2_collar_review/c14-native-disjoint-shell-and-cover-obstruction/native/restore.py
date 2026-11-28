from pathlib import Path
import base64,gzip,hashlib
p=Path(__file__).resolve().parent
b=gzip.decompress(base64.b64decode(b''.join(x.read_bytes()for x in sorted(p.glob('ports.*.b64.txt'))),validate=True))
assert hashlib.sha256(b).hexdigest()==(p/'ports.sha.txt').read_text().strip()
(p/'e07_outer_anisotropic_ports.json').write_bytes(b)
