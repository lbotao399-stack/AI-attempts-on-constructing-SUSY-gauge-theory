"""Exact finite cubical algebra, projective flat connection, and normalization.
 Usage: python3 -I -B verify_adjoint_annuli153.py PINNED_SCOPE
Finite checks, not a Wilson probability or a continuum proof.
"""
from fractions import Fraction as Q
from itertools import combinations,product
from pathlib import Path
import hashlib,sys
P=Path(sys.argv[1])
def pin(name, sha):
 s=(P/name).read_bytes()
 assert hashlib.sha1(b'blob '+str(len(s)).encode()+b'\0'+s).hexdigest()==sha
for nm,h in {'center_quotient_covariant_transport.md':'cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9','soft_center126.md':'9c1f42ff94315a723d67aa61c525a71352a70ed0','replica_seam151.md':'c19ba555723f149a20d7c32ae2a0d05fbd909601','smeared_transmission152.md':'6477cbb79e9d750b019c049837e52a179d270468','smeared_transmission_referee152.md':'ac46579771a295793188ec3d834a920f7d89fb13'}.items(): pin(nm,h)
def echelon(rows):
 piv={}
 for v in rows:
  while v:
   b=v.bit_length()-1
   if b in piv:v ^=piv[b]
   else: piv[b]=v;break
 return piv
def boundary(n, x, I):
 for j in I:
  y=list(x);y[j]=(y[j]+1)%n
  J=tuple(k for k in I if k!=j)
  yield x,J
  yield tuple(y),J
def mat(n,k,lower,higher):
 for x,I in higher:
  v=0
  for a in boundary(n,x,I): v^=1<<lower[a]
  yield v
def check(n):
 sites=list(product(range(n),repeat=4))
 cells=[[(x,I) for x in sites for I in combinations(range(4),k)] for k in (0,1,2,3)]
 maps=[{c:i for i,c in enumerate(l)} for l in cells]
 d1=list(mat(n,1,maps[1],cells[2]));d2=list(mat(n,2,maps[2],cells[3]))
 planes=[]
 for D in combinations(range(4),2):
  plane=sum(1<<idx for idx,(x,I) in enumerate(cells[2]) if I==D and all(x[j]==n//2 for j in range(4) if j not in D))
  planes.append(plane)
  assert plane.bit_count()==n*n
  # No site lies in the open centered ball of radius floor(n/2).
  assert all(max(min(t,n-t) for t in x)>=n//2 for idx,(x,I) in enumerate(cells[2]) if (plane>>idx)&1)
 ranks=[len(echelon(m)) for m in (d1,d2,d2+planes)]
 assert len(d1)-ranks[1]-ranks[0]==6
 assert ranks[2]==ranks[1]+6 and len(d1)-ranks[2]==ranks[0]
 # Every closed generator plane and cube boundary annihilates every exact face.
 for row in d2+planes:
  ivec=0
  while row:
   bit=row&-row;ivec^=d1[bit.bit_length()-1];row^=bit
  assert not ivec
 # Quaternion signed basis units, product via actual Hamilton table.
 idx=((1,2,3,4),(2,-1,4,-3),(3,-4,-1,2),(4,3,-2,-1))
 def mul(a,b):return (1 if a*b>0 else -1)*idx[abs(a)-1][abs(b)-1]
 def inv(q):return q if abs(q)==1 else -q
 def step(x,k):
  y=list(x);y[k]=(y[k]+1)%n;return tuple(y)
 def u(x,k):return (2,3,1,1)[k] if x[k]==n-1 else 1
 b=0
 for i,(x,(j,k)) in enumerate(cells[2]):
  pla=mul(mul(u(x,j),u(step(x,j),k)),mul(inv(u(step(x,k),j)),inv(u(x,k))))
  assert abs(pla)==1
  if pla==-1:b|=1<<i
 assert all((r&b).bit_count()%2==0 for r in d2)
 assert [(p&b).bit_count()%2 for p in planes]==[1,0,0,0,0,0]
 return ranks
for n in (2,3,4):
 print('N',n,'ranks d1,d2,d2+periods',check(n))
# Undo the true conditional normalization and recentering exactly.
p=[Q(i,10) for i in (1,2,3,4)]; x=[-3,2,7,1];y=[1,-8,5,3]
def dot(p,x):return sum(a*b for a,b in zip(p,x))
x=[a-dot(p,x) for a in x];y=[a-dot(p,y) for a in y]
xy=[a*b for a,b in zip(x,y)]
for mask in range(1,15):
 e=[p[i] if mask>>i&1 else 0 for i in range(4)];s=sum(e);g=[(a-b)/(1-s) for a,b in zip(p,e)]
 assert dot(g,xy)-dot(g,x)*dot(g,y)==(dot(p,xy)-dot(e,xy))/(1-s)-dot(e,x)*dot(e,y)/(1-s)**2
assert 4*Q(109845,64000)-6==Q(2769,3200)>0
print('5 immutable inputs; true negative period at three sizes; 14 normalized gates; physical reserve 2769/3200: OK')
