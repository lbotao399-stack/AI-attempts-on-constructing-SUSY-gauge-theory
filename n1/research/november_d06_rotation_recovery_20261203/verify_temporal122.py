"""R122 genuine NB four-edge occupation filter. Exact integer/rational certificate."""
from collections import defaultdict, Counter
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from hashlib import sha1
from math import factorial

HERE=Path(__file__).resolve().parent
for name,sub,pin in [
 ('twocut118.md','r118_research','088349c41de0ce0723df2b5333bb0367c78a1885'),
 ('literal_tail118.md','r118_research','1d9ccb18d5b4af6cdc54680daa4935c7cf584c08'),
 ('long_dtn119.md','r119_research','695a471e40be959e60c88169d28be7bff888f664'),
 ('revisit120.md','r120_research','8e03d4c5de59a08289558215a78ae1480ab8e054'),
 ('temporal121.md','r121_research','2bc525070f8057e655246a0d3e94c5aba62ac27a'),
 ('temporal_review121.md','r121_research','ee8932e5b49574bda0039131506109138bda847b')]:
 p=HERE/name if (HERE/name).exists() else HERE.parent/sub/name
 b=p.read_bytes(); assert sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==pin
D=((1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1))
O=(0,0,0);K=14;q=Q(13669,100000);lam=Q(347,50);S=10**9
def add(p,d): return tuple(a+b for a,b in zip(p,D[d]))
def rot(d,p):
 a=d//2;v=list(p);v[0],v[a]=v[a],v[0]
 if d%2:v[0]=-v[0]
 return tuple(v)
def word(ds,start=O):
 states=[];p=start
 for d in ds: states.append((p,d));p=add(p,d)
 return states
def undir(state):
 p,d=state;return tuple(sorted((p,add(p,d))))
# Exact integer numerator at common denominator Qden^K; no rounding in DP.
den=q.denominator**K
G=defaultdict(int);st={((1,0,0),0):1}; peaks=[]
for k in range(1,K+1):
 nx=defaultdict(int)
 for (p,d),v in st.items():
  for i in range(6):
   if i!=(d^1): nx[add(p,i),i]+=v
 st=nx; weight=q.numerator**k*q.denominator**(K-k)
 for a,v in st.items():G[a]+=v*weight
 assert sum(st.values())==5**k
 peaks.append(max(st.values()))
assert peaks==[1,1,2,6,17,64,256,1004,4336,18324,80720,348708,1570800,6928876]
tail=Q(peaks[-1],5**K)*(5*q)**(K+1)/(1-5*q)
assert tail < Q(119,10**7)
def entry(s,r):
 p,d=s;e,i=r;ep=add(e,i);vec=tuple(b-a for a,b in zip(p,ep))
 return Q(G.get((rot(d,vec),D.index(rot(d,D[i]))),0),den)
def ceil(b):return -((-b.numerator)//b.denominator)
def mulvec(M,u):return [sum(a*b for a,b in zip(row,u)) for row in M]
worst=0;nt=0;sq=0; square_lower=None
for rest in product(range(6),repeat=3):
 ds=(0,)+rest
 if any((i^1)==j for i,j in zip(ds,ds[1:])):continue
 nt+=1;es=word(ds);assert len({undir(e) for e in es})==4
 H=[u for p,d in es for u in [(p,d),(add(p,d),d^1)]]
 R=[[entry(s,r) for r in H] for s in H]
 M=[[ceil(S*(lam-1)*(v+tail)) for v in row] for row in R]
 u=[1]*8
 for _ in range(3):u=mulvec(M,u)
 worst=max(worst,max(u)); assert max(u)*1000 < 997*S**3
 if add(*es[-1])==O:
  sq+=1;rs=list(map(sum,R)); assert len(set(rs))==1
  assert (Q(174,25)-1)*min(rs)>1
  square_lower=rs[0]
assert (nt,sq)==(125,4)
# Root count identity and 4-block discovery in concatenated walks (not NB over breaks).
tests=0
for seed in range(113):
 st0=seed%6;allt=[];blocks=[];bad=[]
 for n in [seed%15, (seed+7)%19, 5+seed%21]:
  ds=[(seed+n)%6] if n else []
  for k in range(1,n):
   opts=[d for d in range(6) if d!=(ds[-1]^1)]
   ds.append(opts[(seed*seed+k*k*3+seed*k+st0)%5])
  es=list(map(undir,word(ds)));allt+=es
  blocks+=[es[i:i+4] for i in range(0,4*(len(es)//4),4)]
  bad+=es[4*(len(es)//4):]
 v=Counter(allt);ell=len(allt);c=sum(n*n for n in v.values());assert c==sum(v[e] for e in allt)
 assert len(bad)<=9 and all(len(set(h))==4 for h in blocks)
 bmax=max([sum(v[e] for e in h) for h in blocks]+[0])
 assert 4*c<=ell*(bmax+4*len(bad));tests+=1
# Strict sufficient delta=1/40: log(lam)>15/8 using geometric-tail rational exp bound.
x=Q(15,8);n=24
ub=sum(x**k/factorial(k) for k in range(n))+x**n/factorial(n)/(1-x/(n+1))
assert ub<lam
print(f'PASS: six pinned inputs, {nt} four-step kernels, {sq} oriented square closures; free tail {float(tail):.8g} (rational comparisons), max certified cube-row < {Q(ceil(Q(worst*10**8,S**3)),10**8)}, {tests} multi-leg captures. Tilt 6.94 passes, 6.96 fails on fixed square (14-step lower row > 1/5.96).')
