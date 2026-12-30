"""Independent finite full fine12 orbit and exact interval sum check."""
import itertools as it,json
from fractions import Fraction as F
from pathlib import Path
# Text artifact contains exact float hex endpoints, no floating summation.
D=json.loads(Path(__file__).with_name('fine12_interval_alias_rows_dec27.json').read_text())
perms=[]
for a in it.permutations([0,2,3]):
 p=list(range(4))
 for i,j in zip([0,2,3],a):p[i]=j
 perms.append(tuple(p))
signs=list(it.product([-1,1],repeat=4))
allp=set(it.product(range(4),repeat=4))
alll=set(it.product([-1,0,1],repeat=4))
seenp=set();lo=hi=F(0);nz=zero=unique=0
for key,rows in D.items():
 p=tuple(map(int,key));porb={tuple((s[i]*p[perm[i]])%4 for i in range(4))for perm in perms for s in signs}
 assert not seenp&porb;seenp|=porb
 stab=[(perm,s)for perm in perms for s in signs if tuple((s[i]*p[perm[i]])%4 for i in range(4))==p]
 covered=set()
 for row in rows:
  l=tuple(row['l']);n=tuple(p[i]+4*l[i]for i in range(4))
  o=set()
  for perm,s in stab:
   w=[s[i]*n[perm[i]]-p[i]for i in range(4)]
   assert all(v%4==0 for v in w)
   o.add(tuple((v//4+1)%3-1 for v in w))
  assert not covered&o,(key,l)
  assert len(o)==row['weight'],(key,l,len(o),row['weight']);covered|=o
  a=F(float.fromhex(row['lo']));b=F(float.fromhex(row['hi']));assert a<=b<0
  lo+=a*len(o)*len(porb);hi+=b*len(o)*len(porb);nz+=len(o)*len(porb);unique+=1
 def zero_rule(l):
  k=[(p[i]+4*l[i])%12 for i in range(4)]
  return any(k[i]==6 for i in (0,2,3)) or all(k[i]==0 for i in (0,2,3))
 missing=alll-covered;expected={l for l in alll if zero_rule(l)}
 assert missing==expected,(key,missing^expected)
 zero+=len(missing)*len(porb)
assert seenp==allp and (nz,zero,unique)==(15960,4776,385),(len(seenp),nz,zero,unique)
lo*=F(3,4*12**4);hi*=F(3,4*12**4)
# outward published enclosing endpoints, decimal rational bounds safely enlarged
assert F('-0.000548150795887480')<=lo<=hi<=F('-0.000548150765883556')
print("PASS 256 coarse p, 15960 strict negative aliases, 4776 symmetry-zero locations, 385 reps")
print("exact three-color sum enclosed",float(lo),float(hi))
