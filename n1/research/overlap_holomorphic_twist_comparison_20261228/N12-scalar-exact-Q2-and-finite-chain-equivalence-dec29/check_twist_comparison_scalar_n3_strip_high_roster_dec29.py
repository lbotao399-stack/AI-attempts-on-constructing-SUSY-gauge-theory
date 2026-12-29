#!/usr/bin/env python3
from pathlib import Path
from hashlib import sha256
from sys import argv
import importlib.util
p=Path(argv[1]) if len(argv)>1 else Path(__file__).with_name('hodge14.py')
assert sha256(p.read_bytes()).hexdigest()=='249f5b3834cf83759be600c57abf05274c1288b7f72db5c2732d00628aafd462'
spec=importlib.util.spec_from_file_location('hodge_pin',p);h=importlib.util.module_from_spec(spec);spec.loader.exec_module(h)
for N,r,first in [(14,8,(46,36,10,46)),(16,10,(8,7,1,8)),(18,12,(0,0,0,0))]:
 rows=[h.test(N,r,b) for b in range((N-r)//2+1)]
 assert rows[0]==first
 if (N,r)==(14,8):
  assert rows[1]==(15,14,1,15) and all(x==(0,0,0,0) for x in rows[2:])
 else:
  assert all(x==(0,0,0,0) for x in rows[1:])
print('PASS exact full Hodge acyclicity of all high n=3 scalar roster grades')
