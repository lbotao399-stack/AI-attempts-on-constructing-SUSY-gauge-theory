"""Exact finite covariance, source pins and wrapped-cubical topology guards; no Wilson simulation."""
from itertools import product, combinations
from fractions import Fraction as F
from collections import defaultdict
from hashlib import sha1
from pathlib import Path
from sys import argv

pins={
 'shift_cone148.md':'2642a938a028c2ec50b0d3364eee38d5ca863607',
 'collar_innovation148.md':'9123c41c0b324e4323e4eab37803f7e54f7df723',
 'smooth_collar148.md':'3a498cfbba873bbcde86c00c5b0bccaee9f3e700',
 'good_domain141.md':'bbcd78327307c00b1669b5a4bc9eeeb2e4fec4d0',
 'ward141.md':'39ee8a6a75d999ead31524edeff52e23edb398d1',
 'ward_slow142.md':'101030f9bf6adcc7dce9a929df64f8cbfd9ba11a',
 'ward_radial143.md':'19968dcd04c41c5cb153ebab174f652e394b979c',
 'ward_radial_referee143.md':'75ba50f0e20a22a651872d483afbcfd98ff1ec3c',
 'clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4'}
base=Path(__file__).resolve().parent.parent
scope=Path("n1/research/november_d06_rotation_recovery_20261203")
roots=[Path(argv[1]), Path(argv[1])/scope] if len(argv)>1 else [base/'r148_packet',base/'r148_input'/scope]
for n,h in pins.items():
    raw=next((p/n).read_bytes() for p in roots if (p/n).is_file())
    assert sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==h,n

# Two-time periodic tubes with a real hard spatial constraint and genuine correlations.
n=6;t=2
inds=list(product(range(n),range(t)))
idx={k:i for i,k in enumerate(inds)}
def val(s,u,a):return s[idx[(u%n,a%t)]]
def score(s,u,a):return 2*val(s,u,a)+val(s,u,1-a)-val(s,u,a)*val(s,u,1-a)
rows=[]
for s in product((0,1),repeat=n*t):
    if any(val(s,u,a)*val(s,u+1,a) for u,a in inds): continue
    w=2**sum(s)*3**sum(val(s,u,a)==val(s,u+1,a) for u,a in inds)*5**sum(val(s,u,0)==val(s,u,1) for u in range(n))
    rows.append((s,w))
Z=sum(w for s,w in rows)
def key(s,ss):return tuple(s[i] for i in ss)
def outside(u):return [i for i,(v,a) in enumerate(inds) if v!=u]
def side(u):return [i for i,(v,a) in enumerate(inds) if v in {(u-1)%n,(u+1)%n}]
def groups(u,a,slots):
    g=defaultdict(lambda:[0,0])
    for s,w in rows:
        k=key(s,slots);g[k][0]+=w*score(s,u,a);g[k][1]+=w
    return {k:F(x,y) for k,(x,y) in g.items()}
pred={};innov={};means=0
for u,a in inds:
    g=groups(u,a,outside(u));h=groups(u,a,side(u))
    for s,w in rows:
        y=score(s,u,a);p=h[key(s,side(u))]
        assert p==g[key(s,outside(u))]
        pred[s,u,a]=p;innov[s,u,a]=y-p;means+=1
    assert sum(w*innov[s,u,a] for s,w in rows)==0
far=0;nontriv=0
for (u,a),(v,b) in product(inds,repeat=2):
    yy=F(sum(w*score(s,u,a)*score(s,v,b) for s,w in rows),Z)
    pp=sum(w*pred[s,u,a]*pred[s,v,b] for s,w in rows)/Z
    ii=sum(w*innov[s,u,a]*innov[s,v,b] for s,w in rows)/Z
    if v not in {(u-1)%n,u,(u+1)%n}:
        assert yy==pp and ii==0;far+=1
    else:
        nontriv+=int(ii!=0)
assert nontriv
# Fourier normalization on two time labels, arbitrary real norm-bounded profile.
profiles=[tuple(F(int((u+i)%3)-1,3) for u in range(n)) for i in range(3)]
for f in profiles:
    assert sum(x*x for x in f)<=1
    c=[]
    for a in range(t):
        c.append(sum(w*sum(f[u]*innov[s,u,0] for u in range(n))*sum(f[v]*innov[s,v,a] for v in range(n)) for s,w in rows)/Z)
    m0=(c[0]+c[1])/2;m1=(c[0]-c[1])/2
    assert m0>=0 and m1>=0 and m0+m1==c[0]
    for W in (F(1,8),F(1,2),F(3,2),F(4)):
        assert min(F(1),W*W)*m1<=W*(m0+m1)

# Explicit full-time tube flux avoidance and temporal seam cut (Z2).
N=6; coords=list(product(range(N),repeat=4))
def nxt(x,j):
    y=list(x);y[j]=(y[j]+1)%N;return tuple(y)
def e(x,j):return int((sum((i+1)*(v+2)**(1+i%2) for i,v in enumerate(x))+17*x[(j+1)%4])%13<6)
def dz(x,i,j):return e(x,i)^e(x,j)^e(nxt(x,i),j)^e(nxt(x,j),i)
pairs=list(combinations(range(4),2))
checks=0
for ell,(i,j) in enumerate(pairs):
    perp=[d for d in range(4) if d not in (i,j)]
    spatial=next(d for d in perp if d!=0)
    for bits in range(64):
        for at in (3,4):
            fixed={d:(at if d==spatial else 1) for d in perp}
            p=0
            for x in coords:
                if any(x[d]!=fixed[d] for d in perp):continue
                assert x[spatial] not in (0,1,5) # full time wrap, spatial cube away
                p ^= dz(x,i,j)^(((bits>>ell)&1) & (x[i]==0) & (x[j]==0))
            assert p==(bits>>ell)&1;checks+=1
def seam(x,j):return int(j==0 and x[0]==N-1)
for x in coords:
    for i,j in pairs:
        assert seam(x,i)^seam(nxt(x,i),j)^seam(nxt(x,j),i)^seam(x,j)==0
assert sum(seam((a,0,0,0),0) for a in range(N))==1

# H^1(S^2 x S^1; F2) rank on a cubical shell times a four-cycle.
T=4;V3=[x for x in product(range(-1,2),repeat=3) if max(map(abs,x))==1]
V=[(a,*x) for a in range(T) for x in V3];vs=set(V)
def step(v,j):
    x=list(v);x[j]+=1
    if j==0:x[0]%=T
    return tuple(x)
E=[(v,j) for v in V for j in range(4) if step(v,j) in vs]
es={e:i for i,e in enumerate(E)}
rows2=[]
for v in V:
    for i,j in pairs:
        e4=[(v,i),(step(v,i),j),(v,j),(step(v,j),i)]
        if all(e in es for e in e4):
            rows2.append(sum(1<<es[e] for e in e4))
def rank(rows):
    piv={}
    for x in rows:
        while x:
            b=x.bit_length()-1
            if b in piv:x^=piv[b]
            else:piv[b]=x;break
    return len(piv)
verts={v:i for i,v in enumerate(V)}
r0=rank([(1<<verts[v])^(1<<verts[step(v,j)]) for v,j in E])
r1=rank(rows2)
assert r0==len(V)-1 and len(E)-r1-r0==1,(len(E),r0,r1)
temporal=sum(1<<es[v,j] for v,j in E if j==0 and v[0]==T-1)
assert all((temporal&row).bit_count()%2==0 for row in rows2)
for v3 in V3:
    assert sum((temporal>>es[((a,*v3),0)])&1 for a in range(T))==1

for eps in (F(1,64),F(1,16)):
 for gam in (F(1,256),F(1,1024)):
    assert F(3,8)+eps+gam-F(1,2)<-F(7,128)
    assert F(3,8)+eps+gam-1<-F(71,128)
print(f'PASS: {len(pins)} source pins; {len(rows)} constrained periodic cylinder states, {means} exact conditional means, {far} exact disjoint-tube orthogonalities/raw substitutions, nonzero near residual; 3 normalized two-frequency mass checks; {checks} translated flux classes, {len(coords)*len(pairs)} seam-closure faces; cubical wrapped shell H^1 rank=1 ({len(V)} vertices,{len(E)} edges,rank d0={r0},rank d1={r1}); both calendars. Finite structure only.')
