#!/usr/bin/env python3
# Exact rational cross-check of pinned existing First hodge14.py, no modular ranks.
from pathlib import Path
from hashlib import sha256
from sys import argv
p=Path(argv[1]) if len(argv)>1 else Path(__file__).resolve().parent.parent/'overlap_adjoint_20261205'/'reduced_differential_20261228'/'hodge14.py'
src=p.read_bytes()
assert sha256(src).hexdigest()=='249f5b3834cf83759be600c57abf05274c1288b7f72db5c2732d00628aafd462'
s=src.decode()
for a,b in [
 ('from sys import argv','from sys import argv\nfrom fractions import Fraction as F'),
 ('v=(A.get(i,0)+t)%P','v=A.get(i,F(0))+t'),
 ('return {x:y*t%P for x,y in A.items()}','return {x:y*t for x,y in A.items()}'),
 ('pow(a[j],-1,P)','F(1,a[j])'),
 ('pow(a[i],-1,P)','F(1,a[i])'),
 ('not any(y%P for y in comm.values())','not any(comm.values())')
]:
 assert s.count(a)==1
 s=s.replace(a,b)
assert '%P' not in s and ',-1,P)' not in s
ns={'__name__':'hodge_exact_rational'}
exec(s,ns)
assert ns['check_single_letters'](14)==630
rows=[ns['test'](14,9,h) for h in range(3)]
assert rows==[(11,10,1,11),(1,1,0,1),(0,0,0,0)]
print('PASS N14 r9 opposite-spin scalar Hodge joint injectivity over exact Q, all h')
