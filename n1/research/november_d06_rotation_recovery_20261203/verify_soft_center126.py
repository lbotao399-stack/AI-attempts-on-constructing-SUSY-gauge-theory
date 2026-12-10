"""Exact Z2 quotient rank on four-dimensional periodic cubical graphs, including the outgoing whiskers."""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
from pathlib import Path
from hashlib import sha1
here=Path(__file__).resolve().parent
b=(here/'soft126.md').read_bytes()
assert sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()=='ee96f1a57344fd9f103fd4d3412654ec44d89177'
kappa=F(109845,64000)
assert 3*(4*kappa-4)/4==F(27507,12800)>2
def rank(rows):
 basis={}
 for a in rows:
  while a and a.bit_length() in basis:a^=basis[a.bit_length()]
  if a:basis[a.bit_length()]=a
 return len(basis)
nt=0
for side,widths in [(2,(3,3,3,3)),(3,(2,3,2,3)),(3,(3,2,4,3,2,4)),(2,(4,3,4,4,3,3,5,2))]:
 n=sum(widths); k=len(widths)//2
 labels=[i%2 for i,d in enumerate(widths) for _ in range(d)]
 verts=list(product(range(n),range(side),range(side),range(side)))
 def step(v,j):
  u=list(v);u[j]=(u[j]+1)%(side if j else n);return tuple(u)
 for parity in range(2):
  ed={(v,j):i for i,(v,j) in enumerate((v,j) for v in verts if labels[v[0]]==parity for j in range(4))}
  vertex=defaultdict(int); wraps=[0]*4;faces=[]
  for (v,j),i in ed.items():
   w=step(v,j);vertex[v]^=1<<i;vertex[w]^=1<<i
   if v[j]==(side if j else n)-1:wraps[j]^=1<<i
   for l in range(j+1,4):
    edges=[(v,j),(w,l),(step(v,l),j),(v,l)]
    if all(a in ed for a in edges):
     row=0
     for a in edges:row^=1<<ed[a]
     faces.append(row)
  exact=rank(vertex.values()); globals_=rank(list(vertex.values())+wraps)
  cocycle=len(ed)-rank(faces)
  assert exact==len(vertex)-k and cocycle-exact==3*k and globals_-exact==3
  assert cocycle-globals_==3*(k-1)
  for q in wraps:assert all((q&a).bit_count()%2==0 for a in faces)
  nt+=1
print(f'PASS native center-tail exponent, 1 source pin, {nt} cyclic four-dimensional parity subcomplex ranks: local flat classes, global cochain images and remaining 3(k-1) relative bits.')
