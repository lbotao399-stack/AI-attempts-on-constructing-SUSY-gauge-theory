"""Exact independent finite conditional-block and scale arithmetic; not Wilson sampling."""
from pathlib import Path
from fractions import Fraction as Q
from itertools import product
from hashlib import sha1
from collections import defaultdict
from sys import argv
src=Path(argv[1]) if len(argv)>1 else Path(__file__).resolve().parent
pins={'parallel_block_poisson.md':'a8465a675bb4519053a0af14a384deff83ff78c6',
      'clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4',
      'ward_slow142.md':'101030f9bf6adcc7dce9a929df64f8cbfd9ba11a',
      'shift_cone148.md':'2642a938a028c2ec50b0d3364eee38d5ca863607'}
for n,h in pins.items():
    b=(src/n).read_bytes()
    assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h,n
# Strongly correlated positive periodic nearest-neighbor law. Three translated
# active update families each resample separated one-site blocks.
N=12; states=list(product((-1,1),repeat=N))
weights=[2**sum(u[j]==u[(j+1)%N] for j in range(N))*3**sum(x==1 for x in u) for u in states]
Z=sum(weights)
families=[set(range(g,N,3)) for g in range(3)]
keys=[]; denominators=[]
for active in families:
    inactive=sorted(set(range(N))-active)
    keys.append([tuple(u[j] for j in inactive) for u in states])
    den=defaultdict(int)
    for k,w in zip(keys[-1],weights): den[k]+=w
    denominators.append(den)
def P(g,F):
    acc=defaultdict(Q)
    for k,w,f in zip(keys[g],weights,F): acc[k]+=w*f
    return [acc[k]/denominators[g][k] for k in keys[g]]
def sub(a,b): return [x-y for x,y in zip(a,b)]
def add(a,b): return [x+y for x,y in zip(a,b)]
def scale(a,t): return [t*x for x in a]
def inner(a,b): return sum(w*x*y for w,x,y in zip(weights,a,b))/Z
def K(f):
    rows=[P(g,f) for g in range(len(families))]
    return [sum(vals)/len(families) for vals in zip(*rows)]
def A(f): return sub(f,K(f))
def mean(f): return sum(w*x for w,x in zip(weights,f))/Z
def centered(f):
    m=mean(f);return [x-m for x in f]
Y=[centered([Q(s[i]) for s in states]) for i in range(N)]
# The law is genuinely correlated. Exact projection powers are nontrivial.
assert inner(Y[0],Y[1])!=0 and inner(A(Y[0]),A(Y[0]))>0
# Lags well beyond the support of A(Q_s(K)Y); exact conditional independence
# and degree one p(u)=(2u-1+delta)/(1+delta).
delta=Q(1,3); a=2/(1+delta)
def poly(f):return add(scale(K(f),a),scale(f,1-a))
far=0
for i in range(N):
    j=(i+N//2)%N
    assert inner(Y[i],Y[j])==inner(poly(Y[i]),poly(Y[j]))
    far+=1
# Guarded averaged innovation versus boundary means. The unnormalized sign
# wave uses 1/sqrt N only as a deterministic common scale, cancel it here.
phases=[(-1)**j for j in range(N)]
Fg=[]
for g,active in enumerate(families):
    Fg.append([sum(phases[j]*Y[j][z] for j in active) for z in range(len(states))])
Rg=[sub(f,P(g,f)) for g,f in enumerate(Fg)]
R=[sum(v)/len(families) for v in zip(*Rg)]
B=[sum(v)/len(families) for v in zip(*[P(g,f) for g,f in enumerate(Fg)])]
Ysum=[sum(phases[j]*Y[j][z] for j in range(N)) for z in range(len(states))]
assert add(R,B)==scale(Ysum,Q(1,3))
avgvar=sum(inner(r,r) for r in Rg)/len(families)
# Conditional centered sources in independent active blocks are orthogonal,
# despite nonzero correlations between different held exteriors.
orth=0
for g,active in enumerate(families):
    for i,j in product(active,repeat=2):
        if i!=j:
            assert inner(sub(Y[i],P(g,Y[i])),sub(Y[j],P(g,Y[j])))==0
            orth+=1
vlist=[Y[0], Y[1], add(Y[0],Y[1]),Ysum,R,B,K(Ysum)]
for v in vlist:
    d=sum(inner(r,r) for r in [sub(v,P(g,v)) for g in range(len(families))])/len(families)
    assert d==inner(v,A(v)) and inner(v,R)**2<=d*avgvar
# Anisotropic fixture: a correlated two-site spatial slice in each of six times.
# Active blocks span the whole spatial slice, but have one time step. Exact
# conditional support ignores spatial diameter. This is a structural test.
nt,nsp=6,2
rs=list(product((-1,1),repeat=nt*nsp))
def ix(t,x): return (t%nt)*nsp + x
rw=[2**(sum(st[ix(t,x)]==st[ix(t+1,x)] for t in range(nt) for x in range(nsp))
       +sum(st[ix(t,0)]==st[ix(t,1)] for t in range(nt))) for st in rs]
rz=sum(rw)
rkeys=[];rden=[]
for g in range(3):
    exterior=[ix(t,x) for t in range(nt) if t%3!=g for x in range(nsp)]
    kk=[tuple(st[j] for j in exterior) for st in rs]
    dd=defaultdict(int)
    for k,w in zip(kk,rw):dd[k]+=w
    rkeys.append(kk);rden.append(dd)
def rp(g,f):
    a=defaultdict(Q)
    for k,w,z in zip(rkeys[g],rw,f):a[k]+=w*z
    return [a[k]/rden[g][k] for k in rkeys[g]]
def rk(f):return [sum(v)/3 for v in zip(*(rp(g,f) for g in range(3)))]
def rinner(f,h):return sum(w*x*y for w,x,y in zip(rw,f,h))/rz
def rpoly(f):return add(scale(rk(f),a),scale(f,1-a))
rfar=0
for x,z in product(range(nsp),repeat=2):
    f=[Q(st[ix(0,x)]) for st in rs];h=[Q(st[ix(3,z)]) for st in rs]
    assert rinner(f,h)==rinner(rpoly(f),rpoly(h))
    rfar+=1
# Normalized temporal sum with θ proportional to shortest label.
checks=0
for N in (32,64,127,256):
    for L in (3,7,13):
        for W in (Q(1,N),Q(1,8),Q(3,16)):
            s=sum((Q(j,N)**2)*min(Q(j,N),W*W/Q(j,N))
                  for j in range(1,min(N//2,N//L)+1))*2/N
            assert s<=2*W*W/(L*L)
            checks+=1
for k,x in ((Q(3,10),Q(1,2)),(Q(3,5),Q(1))):
    assert 6*k+Q(1,16)+2*Q(1,128)-4*x<0
for k,x in ((Q(3,5),Q(1,2)),(Q(9,10),Q(1))):
    assert 3*k+Q(1,16)+2*Q(1,128)-4*x<0
print(f'4 actual blob pins; {len(states)} exact correlated Gibbs states, {far} opposite pair filter equalities, {orth} active-block orthogonalities, {len(vlist)} extra-energy CS tests, {checks} cyclic weight sums, {rfar} anisotropic opposite-time pair equalities, both calendars. Finite algebra only.')
