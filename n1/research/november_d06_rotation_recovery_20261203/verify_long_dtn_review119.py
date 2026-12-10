"""Independent exact finite fixtures; not a formalization of the Wilson transfer."""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
from math import comb, factorial
from hashlib import sha256
from pathlib import Path
root=Path(__file__).resolve().parent
# Truly noncommuting SO(3) transport. Modify only chosen factors of a word;
# for a negative visit the real and its correction exchange placement.
def mm(A,B):return tuple(tuple(sum(x*y for x,y in zip(row,col)) for col in zip(*B)) for row in A)
def tr(A):return tuple(zip(*A))
def plus(A,B,sgn=1):return tuple(tuple(a+sgn*b for a,b in zip(x,y)) for x,y in zip(A,B))
def chain(*args):
    z=I
    for a in args:z=mm(z,a)
    return z
I=((1,0,0),(0,1,0),(0,0,1))
O=plus(I,I,-1)
p,q=F(3,5),F(4,5)
X=((1,0,0),(0,p,-q),(0,q,p));Y=((p,0,q),(0,1,0),(-q,0,p)); H=[X,Y];Q=[Y,mm(Y,X)]
count=0
for n in range(1,5):
 for w in product((0,1,2,3),repeat=n):
    G=[mm(tr(Q[e]),H[e]) for e in range(2)]
    actual=chain(*[G[v//2] if v%2==0 else tr(G[v//2]) for v in w])
    z=O
    for sel in product((0,1),repeat=n):
        A=I
        for v,k in zip(w,sel):
            e=v//2
            f=mm(plus(tr(Q[e]),I,-1) if k else I,H[e]) if v%2==0 else mm(tr(H[e]),plus(Q[e],I,-1) if k else I)
            A=mm(A,f)
        z=plus(z,A)
    assert z==actual;count+=1
# Mixed interval weight with growing output polynomial for either half-power;
# rational toy electric half values (do not claim physical spectral data).
lab=list(product(range(3),range(3))); idx={x:i for i,x in enumerate(lab)}
def vecrot(v,i,j,a,b):z=list(v); z[i],z[j]=a*v[i]-b*v[j],b*v[i]+a*v[j];return z
def mat(v,rev=False):
    pairs=[(0,4),(2,5),(3,7)]
    for i,j in (reversed(pairs) if rev else pairs):v=vecrot(v,i,j,p,-q if rev else q)
    return v
half=lambda j:F(1,2**(j*j))
aw=0
for h1,h2 in product(range(4),repeat=2):
 for sign,rev in product((-1,1),(False,True)):
  for probe in range(6):
   v=[F(((i+1)*(probe+2)%11)-5,i+1) for i in range(9)]
   k=[half(i)*half(j) for i,j in lab]; w=[(1+i)**h1*(1+j)**h2 for i,j in lab]
   mx=mat([v0*kv**-sign for v0,kv in zip(v,k)],rev)
   lhs=sum((m*kv**sign*ww)**2 for m,kv,ww in zip(mx,k,w))
   # Replace u by its upper endpoint separately from decreasing v.
   rhs=0
   for x,kv,val in zip(lab,k,v):
    big=tuple(min(2,i+1) for i in x);small=tuple(max(0,i-1) for i in x)
    kcap=half(small[0])*half(small[1]) if sign==1 else (half(big[0])*half(big[1]))**-1
    rhs+=((1+big[0])**h1*(1+big[1])**h2*kcap*kv**-sign*val)**2
   assert lhs<=rhs;aw+=1
# Determine first-return law via *unrestricted* cubic NB walks hitting either
# target orientation at n followed by scalar renewal deconvolution (reflection).
dirs=((1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1))
cur={(1,0,0,0):1}; hits=[1];first=[0]
for n in range(1,29):
 nx=defaultdict(int)
 for (x,y,z,i),c in cur.items():
  for j,(a,b,d) in enumerate(dirs):
   if j!=(i^1):nx[x+a,y+b,z+d,j]+=c
 cur=nx;hits.append(cur.get((1,0,0,0),0)+cur.get((0,0,0,1),0))
 first.append(hits[n]-sum(first[j]*hits[n-j] for j in range(1,n)))
 assert first[-1]>=0
assert first[1:9]==[0,0,0,4,16,44,256,748]
assert first[-1]==12713396484360016
q0=F(1367,10000)
rf=sum(u*q0**i for i,u in enumerate(first))+F(141948996,5**16)*(5*q0)**29/(1-5*q0)
assert 341*rf<1<342*rf
# Derive min-cost vs max visits and distinct thresholds without substituting
# the return-price numerical threshold for the analytic delta.
nh=0
for a in product(range(4),repeat=3):
 for b in product(range(4),repeat=3):
  d=[i+j for i,j in zip(a,b)]; L=sum(d)
  Qs=[sum(i*j for i,j in zip(x,d)) for x in (a,b)]
  assert min(Qs)<=min(max(a),max(b))*L
  assert all(sum(i*i for i in x)<=Q for x,Q in zip((a,b),Qs));nh+=1
# Factorial and zero-touched-link cost for grouped marked subsets
for k in range(1,257):
 assert k**k<=3**k*factorial(k) and factorial(k//2)**2<=factorial(k)
print(f"PASS: {count} exact oriented SO(3) matrix words with all selected-visit subsets; {aw} polynomial-weighted two-link interval-Abel/reverse orientations; 28 first returns independently via unrestricted-walk renewal, 341<1/Rbound<342; {nh} cost shapes; 256 factorial controls")
