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


N=12
assert ns['check_single_letters'](N)==468
# Every modular-full Hodge block is exact by positive definite Fock adjoint, and every
# deficient block is replayed over Q. The original pinned module supplies dimensions
# by exact character subtraction and checks raising, d^2, and adjoint identities.
import importlib.util
sp=importlib.util.spec_from_file_location('hodge_mod',p)
m=importlib.util.module_from_spec(sp);sp.loader.exec_module(m)
mr=[];dr=[];hr=[]
for r in range(10):
 rows=[]
 for h in range((N-r)//2+1):
  row=m.test(N,r,h)
  if row[3]<row[0]:
   x=ns['test'](N,r,h)
   assert x==row
  rows.append(row)
 mr.append(sum(x[0] for x in rows))
 dr.append(sum(x[2] for x in rows))
 hr.append(sum(x[0]-x[3] for x in rows))
assert mr==[11,37,104,238,303,212,103,42,9,0]
assert dr==[9,25,76,155,141,70,33,9,0,0]
assert hr==[2,3,3,7,7,1,0,0,0,0]
print('PASS complete N12 scalar classical dimensions/ranks over characteristic zero')
