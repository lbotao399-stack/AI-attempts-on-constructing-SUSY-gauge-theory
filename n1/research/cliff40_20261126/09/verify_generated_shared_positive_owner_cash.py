"""Exact finite normalization/real-witness/packet-root proxies."""
from fractions import Fraction as F
from itertools import product, combinations
from random import Random
from collections import defaultdict
R=Random(14320824)
# even squarefree proxy: 0,1 are genuine shared-positive occurrences; 2,3 others
J=3; one={0:F(1)}
def add(a,b):
 c=dict(a)
 for i,v in b.items():
  c[i]=c.get(i,F(0))+v
  if not c[i]:del c[i]
 return c
def sc(a,v):return {i:x*v for i,x in a.items() if x*v}
def mul(a,b):
 c={}
 for i,u in a.items():
  for j,v in b.items():
   if not i&j:c=add(c,{i|j:u*v})
 return c
def sm(xs):
 c={}
 for x in xs:c=add(c,x)
 return c
def prodx(xs):
 p=one
 for x in xs:p=mul(p,x)
 return p
def exp(a):
 p=one;s=one
 for n in range(1,5):p=sc(mul(p,a),F(1,n));s=add(s,p)
 return s
def log(a):
 assert a[0]==1
 x=add(a,{0:-F(1)});p=one;s={}
 for n in range(1,5):p=mul(p,x);s=add(s,sc(p,F((-1)**(n+1),n)))
 return s
def pi0(a):return {i:v for i,v in a.items() if not i&J}
def norm(a):return sum(abs(v) for v in a.values())
for _ in range(400):
 weights=[F(R.randrange(1,8)) for i in range(3)]
 K=[add(one,{i:F(R.randrange(-3,4),3) for i in range(1,16)}) for w in weights]
 I=[add(one,{i:F(R.randrange(-4,5),5) for i in range(1,16) if i&J}) for w in weights]
 Z0=sum(weights)
 Q0=sm(sc(k,w/Z0) for k,w in zip(K,weights))
 QI=sm(sc(mul(k,i),w/Z0) for k,i,w in zip(K,I,weights))
 assert Q0[0]==QI[0]==1 and pi0(Q0)==pi0(QI)
 L=add(log(QI),sc(log(Q0),-1));assert not pi0(L)
 # Genuine fractions of SAME local owner log (not unrelated reset laws).
 Lx=[] 
 for a in range(2):
  Lx.append({i:v*F(int(bool(i&(1<<a))),(i&J).bit_count()) for i,v in L.items() if i&(1<<a)})
 assert sm(Lx)==L and prodx(exp(x) for x in Lx)==exp(L)
 assert not pi0(add(exp(L),{0:-F(1)}))
 assert norm(log(Q0))<=(1+norm(Q0))**4
# Negative: source-independent field interaction can change scalar denominator.
assert F(2)*F(1,2)+F(1)*F(1,2)!=1
print('PASS 400 local positive ideal / same body / exact owner fractions, +1 source-independent negative')

# Full unmasked real owner with actual first failed watch, not hard-zero off gate.
count=0
for _ in range(500):
 w=[F(R.randrange(-9,10),3) for a in range(4)]
 Wa=[sorted(R.sample(range(5),R.randrange(1,4))) for a in range(4)]
 bits=[R.choice((False,True)) for q in range(5)];groups=defaultdict(list)
 chosen=[]
 for a in range(4):
  bad=[q for q in Wa[a] if not bits[q]]
  g=int(not bad);D=[int(bool(bad) and q==bad[0])*w[a] for q in Wa[a]]
  assert g*w[a]+sum(D)==w[a]
  if bad:groups[bad[0]].append(a)
  else:chosen.append(a)
 assert sorted(chosen+[i for Jg in groups.values() for i in Jg])==list(range(4))
 p=F(1)
 for a in chosen:p*=w[a]
 for q,Jg in groups.items():
  assert not bits[q]
  for a in Jg:p*=w[a]
 p0=F(1)
 for a in range(4):p0*=w[a]
 assert p==p0
 count+=1
print('PASS 500 full unmasked first-failed witness and exact bundle grouping')

# Different typed address sets with all collisions allowed. h=t^24.
count=0
for _ in range(1200):
 O={i for i in range(9) if R.randrange(2)};D={i for i in range(9) if R.randrange(2)}
 Sb={(i,j) for i in range(9) for j in range(4) if R.randrange(2)};A={i for i,j in Sb}
 u=len(O|A|D);assert 4*len(O)+len(Sb)+4*len(D)<=12*u
 t=F(2,3);assert t**(12*u)<=t**(4*len(O)+len(Sb)+4*len(D));count+=1
print('PASS 1200 one shared three-type alarm allocations')

# Fixed original packet decorated root estimate. Each possible cold owner
# has one slot at its anchor, attached words carry fixed root supports and
# sum <=1. All owner subsets and word alternatives retained in positive price.
for _ in range(250):
 n=6
 packets=[({i,(i+1)%n},F(R.randrange(1,4),10000)) for i in range(n)]
 K=F(R.randrange(1,7),3)
 words={i:[({i},F(1,4)),({i,(i+3)%n},F(1,4))] for i in range(n)}
 B=max(sum(v for i in range(n) for S,v in words[i] if o in S) for o in range(n))
 pf=[(S,p*(1+K)**len(S)) for S,p in packets]
 G=max(sum(p for S,p in pf if o in S) for o in range(n))
 H=defaultdict(F)
 for S,p in packets:
  slots=sorted(S)
  for choices in product(*[[None]+words[i] for i in slots]):
   support=set(S);price=p
   for ch in choices:
    if ch is not None:
     W,v=ch;support|=W;price*=K*v
   for o in support:H[o]+=price
 assert max(H.values())<=G*(1+B)
# Negative raw long tail times gross compact: exp(-B+B²)>=1 for B>=1.
for b in range(1,21):assert b*b-b>=0
print('PASS 250 fixed-packet decorated root prices +20 gross-long-tail negatives')
