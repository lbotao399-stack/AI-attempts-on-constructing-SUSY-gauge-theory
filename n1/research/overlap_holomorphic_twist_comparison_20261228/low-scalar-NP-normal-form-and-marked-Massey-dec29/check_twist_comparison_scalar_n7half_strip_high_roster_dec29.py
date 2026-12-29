#!/usr/bin/env python3
from pathlib import Path
from hashlib import sha256
from sys import argv
import importlib.util
p=Path(argv[1]) if len(argv)>1 else Path(__file__).with_name('hodge14.py')
assert sha256(p.read_bytes()).hexdigest()=='249f5b3834cf83759be600c57abf05274c1288b7f72db5c2732d00628aafd462'
spec=importlib.util.spec_from_file_location('hodge_pin',p);h=importlib.util.module_from_spec(spec);spec.loader.exec_module(h)

expected={
 (14,7):[(127,91,36,127),(119,105,14,119),(15,15,0,15),(0,0,0,0)],
 (16,9):[(78,71,7,78),(26,26,0,26),(0,0,0,0),(0,0,0,0)],
 (18,11):[(9,9,0,9),(0,0,0,0),(0,0,0,0),(0,0,0,0)],
 (20,13):[(0,0,0,0)]*4}
for (N,r),want in expected.items():
 rows=[h.test(N,r,b) for b in range((N-r)//2+1)]
 assert rows==want
print('PASS exact full Hodge acyclicity of all high n=7/2 scalar roster grades')
