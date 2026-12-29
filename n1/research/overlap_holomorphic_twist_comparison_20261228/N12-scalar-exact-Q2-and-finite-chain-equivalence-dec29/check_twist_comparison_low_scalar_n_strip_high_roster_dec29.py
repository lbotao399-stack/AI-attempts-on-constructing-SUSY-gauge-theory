#!/usr/bin/env python3
from pathlib import Path
from hashlib import sha256
from sys import argv
import importlib.util
p=Path(argv[1]) if len(argv)>1 else Path(__file__).with_name('hodge14.py')
assert sha256(p.read_bytes()).hexdigest()=='249f5b3834cf83759be600c57abf05274c1288b7f72db5c2732d00628aafd462'
spec=importlib.util.spec_from_file_location('hodge_pin',p);h=importlib.util.module_from_spec(spec);spec.loader.exec_module(h)
for N,r in [(14,10),(16,11)]:
 rows=[h.test(N,r,b) for b in range((N-r)//2+1)]
 assert rows[0]==(1,1,0,1) and all(x==(0,0,0,0) for x in rows[1:])
for N,expected in [(2,[(0,0),(0,0),(1,0)]),(4,[(1,0),(1,0),(0,0),(1,1),(1,0)])]:
 for r,(a,b) in enumerate(expected):
  rows=[h.test(N,r,k) for k in range((N-r)//2+1)]
  assert sum(x[0] for x in rows)==a and sum(x[2] for x in rows)==b
  # deficient lines explicit low unit S/B/C: adjacent zero or differential on constant B is zero.
  if sum(x[0]-x[3] for x in rows):
   assert (N,r) in [(2,2),(4,0),(4,1)]
print('PASS exact low-strip additional high zeros and small scalar classical roster')
