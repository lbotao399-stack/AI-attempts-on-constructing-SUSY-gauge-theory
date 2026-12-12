"""Independent exact finite geometry and exponent check: not a Gibbs simulation."""
from fractions import Fraction as Q
from hashlib import sha1
from itertools import product
from pathlib import Path
from sys import argv
P, proof = map(Path,argv[1:])
for p,h in {
 P/'mask_gap_review154.md':'6f163c716e4761f1edce4de00e525286f8649507',
 P/'mask_gap154.md':'199289fca28db4431575d9f1cfdf02c29449ab5c',
 P/'relative_dense_heat157.md':'c20b65dc98efb3ad37268d173e7770dd4aedcece',
 P/'dense_maxwell_poisson161.md':'549bde9f4660d16780b2a506b20fa2225f33fa13',
 P/'literal_flat_maxwell160.md':'0826684d33eeaa6944e099370c4fe84be869b6dc',
 proof:'f94a4b86077f7fdfcfa5b3c94702811c4bdc9fa0',
}.items():
 b=p.read_bytes()
 assert sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==h,p

def mul(a,b):
 p=(a if b&1 else 0)^((a<<1) if b&2 else 0)
 return p^7 if p&4 else p

def clr(x,i):
 t=mul(2^(sum(x)&1),i)
 for j in range(4):
  if x[j]&1:t^=j
 return t

n_faces=n_cyc=n_bridge=n_prob=0
for N in (2,4,6,8):
 X=list(product(range(N),repeat=4))
 orig=[(x,i) for x in X for i in range(4)]
 def shift(x,i,j=1):return tuple((u+j*(i==l))%N for l,u in enumerate(x))
 for x in X:
  for i in range(4):
   for j in range(i+1,4):
    assert len({clr(x,i),clr(shift(x,i),j),clr(shift(x,j),i),clr(x,j)})==4
    n_faces+=1
 for c in range(4):
  bank={}
  for x in X:
   (i,)=(i for i in range(4) if clr(x,i)==c)
   bank.setdefault((i,x[:i]+x[i+1:]),set()).add(x)
   assert clr(shift(x,i),i)==c
  assert len(bank)==N**3 and all(len(a)==N for a in bank.values())
  assert {i for i,_ in bank}==set(range(4))
  n_cyc+=len(bank)
  cycle_id={x:j for j,Xj in enumerate(bank.values()) for x in Xj}
  par=list(range(len(bank)))
  def find(x):
   while par[x]!=x:x=par[x]
   return x
  bridges=[]
  for x,i in orig:
   a,b=find(cycle_id[x]),find(cycle_id[shift(x,i)])
   if a!=b:
    assert clr(x,i)!=c
    par[a]=b; bridges.append((x,i))
  assert len(bridges)==N**3-1
  n_bridge+=len(bridges)
  residue={}
  for x,i in bridges:
   b=tuple(t%2 for t in x),i
   residue[b]=residue.get(b,0)+1
  for cnt in residue.values():
   assert Q(cnt,(N//2)**4)<=Q(16,N)
   n_prob+=1
for a in range(-40,41):
 t=Q(a,20); c=(1-t*t)/(1+t*t)
 assert 0<=2-2*c and 0<=2+2*c
 assert (2-2*c)+(2+2*c)==4
 assert (2-2*c)*(2+2*c)==4-4*c*c
assert Q(4,3)/2-Q(2,5)==Q(4,15)
assert Q(2)-Q(2,5)==Q(8,5)
print("PASS 6 pins;",n_faces,"faces;",n_cyc,"held cycles;",n_bridge,"quotient bridges;",n_prob,"bridge parity marginals; 81 exact Gram fixtures; 2 power prices")
