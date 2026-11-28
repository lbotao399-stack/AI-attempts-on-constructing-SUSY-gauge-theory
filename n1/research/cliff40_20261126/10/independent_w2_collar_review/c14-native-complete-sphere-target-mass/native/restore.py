import base64,gzip,hashlib
from pathlib import Path
p=Path(__file__).resolve().parent
raw=gzip.decompress(base64.b64decode(b''.join(x.read_bytes() for x in sorted(p.glob('fourier-part*.b64.txt'))),validate=True))
assert hashlib.sha256(raw).hexdigest()==(p/'fourier.sha.txt').read_text().strip()
(p/'e07_kl_wide_x_sphere_mass4n_fourier.json').write_bytes(raw)
