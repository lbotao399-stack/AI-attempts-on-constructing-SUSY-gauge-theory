"""Independent orbit enumeration/exact endpoint sum. Does not recompute interval matrix response."""
import json,sys,itertools as it
from fractions import Fraction as F
from pathlib import Path
P=Path(__file__).with_name("fine9_interval_alias_rows_dec27.json")
D=json.loads(P.read_text())
AX=1
all_l=set(it.product([-1,0,1],repeat=4))
def permute_signed(v,perms,signs):
 return {tuple(s[i]*v[p[i]] for i in range(4)) for p in perms for s in signs}
perms=[]
for a in it.permutations([0,2,3]):
 p=list(range(4))
 for i,j in zip([0,2,3],a): p[i]=j
 perms.append(tuple(p))
signs=list(it.product([-1,1],repeat=4))
seen_coarse=set();lo=hi=F(0);nz=zero=0;uniq=0
for key,rows in D.items():
 p=tuple(map(int,key))
 orb=permute_signed(p,perms,signs)
 assert not seen_coarse&orb;seen_coarse|=orb
 # stabilize p exactly and preserve axial line; all such operations enumerate alias symmetries
 stab=[(perm,s) for perm in perms for s in signs if tuple(s[i]*p[perm[i]] for i in range(4))==p]
 covered=set()
 for row in rows:
  l=tuple(row['l']);orbl={tuple(s[i]*l[perm[i]] for i in range(4)) for perm,s in stab}
  assert not orbl&covered,(key,l)
  covered|=orbl
  assert len(orbl)==row['weight']
  a=F(float.fromhex(row['lo']));b=F(float.fromhex(row['hi']));assert a<=b<0
  lo+=a*len(orbl)*len(orb);hi+=b*len(orbl)*len(orb)
  nz+=len(orbl)*len(orb);uniq+=1
 missing=all_l-covered
 expected={tuple(i if j==AX else 0 for j in range(4)) for i in [-1,0,1]} if key in ('0000','0100') else set()
 assert missing==expected,(key,missing)
 zero+=len(missing)*len(orb)
assert seen_coarse==all_l and (nz,zero,uniq)==(6552,9,170)
lo*=F(3,4*9**4);hi*=F(3,4*9**4)
assert F(float.fromhex('-0x1.f60f23fdbc049p-12'))<=lo<=hi<=F(float.fromhex('-0x1.f60f23fdbb54bp-12'))
print("PASS 81 coarse p, 6552 negative alias instances, 9 symmetry-zero locations, 170 explicit independent reps")
print("exact endpoint sum enclosed",float(lo),float(hi))
