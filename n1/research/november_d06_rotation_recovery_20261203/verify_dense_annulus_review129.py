"""R129 independent referee: exact finite interface/matching/Weyl controls.
The finite quaternion-group kernel models Haar algebra, not Wilson Bessel tails.
"""
from pathlib import Path
from hashlib import sha1
from fractions import Fraction as F
from itertools import product
from random import Random
from math import prod
def tr(A):return list(map(list,zip(*A)))
def mv(A,x):return [sum(v*w for v,w in zip(row,x)) for row in A]
def mm(A,B):
    B=tr(B);return [[sum(v*w for v,w in zip(row,col)) for col in B] for row in A]
def hd(A,B,k=1):return [[v+k*w for v,w in zip(row,col)] for row,col in zip(A,B)]
def ident(n):return [[int(i==j) for j in range(n)] for i in range(n)]
def diagvec(x):return [[v*int(i==j) for j in range(len(x))] for i,v in enumerate(x)]
def directsum(A,B):
    return [r+[0]*len(B) for r in A]+[[0]*len(A)+r for r in B]
def sqnorm(v):return sum(i*i for i in v)
def hs(A):return sum(map(sqnorm,A))

here=Path(__file__).resolve().parent
pins={
 "dense_bridge129.md":"34d939677164e4aa575f9c008763cc22d6a5e2ad",
 "lift_mgf_candidate.md":"e7c6b042fa24ed4d3bd7d59c7adb75302418b9c4",
 "lift_mgf_review.md":"3b8e8b80d4fd76eb71952dfc9c1ab4302b061a0e",
 "spectral104_candidate.md":"79d73d2dbc77ab897433e86002953679051fe40a",
 "dense_annulus129.md":"7c0ccf958c34e7de3eb66174c03c8835722dbfbc",
 "screw128.md":"fa338596c6254e23c0c4b3b6bfc5e9ac7d80f94c",
 "screw_review128.md":"b1c9a364c10a1f2aa3d946c0e3dfb390be4f43e0",
 "screw_density128.md":"cfd2e8ce1e784267a3c4863f756fe414720a9cb5",
 "screw_density_review128.md":"eb02e2b62b8ea357922b4288af57207aa1bcdd97",
 "source_transfer_theorem.md":"75324f1cb1179284b54652d2eb2dc8f16e2087a5",
 "electric_bernstein119.md":"7d9e86587f766ce563a97d0278a525b7e9adea10",
 "electric_bernstein_review119.md":"f4917cc5573912815f2636114d306ee8bd0e0053"}
def blob(b): return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
for name,want in pins.items():
    opts=[here/name]+[here.parent/d/name for d in ('r128_research','r119_research','r107_research','r104_research','r128_leads/flat_replay')]
    if name=='source_transfer_theorem.md':
        opts.extend(a/'archive/dormant_routes/native_25_26/stage25_20261124'/name for a in here.parents)
    assert any(p.is_file() and blob(p.read_bytes())==want for p in opts),name

# Q8 labels signed 1,i,j,k. Genuine SU(2) subgroup; use rational class weights
# for a positive central normalized half-convolution. Two vertices / parallel edges.
G=[1,-1,2,-2,3,-3,4,-4]
def mul(x,y):
    a,b=abs(x),abs(y);sg=(1 if x*y>0 else -1)
    if a==1:return sg*b
    if b==1:return sg*a
    if a==b:return -sg
    return sg*({(2,3):4,(3,4):2,(4,2):3,(3,2):-4,(4,3):-2,(2,4):-3}[a,b])
def inv(x):return x if abs(x)==1 else -x
assert all(mul(mul(x,y),z)==mul(x,mul(y,z)) for x,y,z in product(G,repeat=3))
def conj(x,y):return mul(mul(x,y),inv(x))
w={1:11,-1:5,2:3,-2:3,3:2,-3:2,4:1,-4:1}
assert all(w[conj(x,y)]==w[y]==w[inv(y)] for x,y in product(G,repeat=2))
U=list(product(G,repeat=2));idx={u:j for j,u in enumerate(U)}
def action(u,g):
    a,b=g;return tuple(mul(mul(a,z),inv(b)) for z in u)
def hol(u):return mul(u[0],inv(u[1]))
def matter(x):return 1 if abs(x) in (1,2) else -1
assert all(matter(mul(x,y))==matter(x)*matter(y) for x,y in product(G,repeat=2))
act=[[idx[action(u,g)] for u in U] for g in U]
L=[[w[mul(inv(u[0]),y[0])]*w[mul(inv(u[1]),y[1])] for y in U] for u in U]
assert L==tr(L) and all(sum(w.values())**2==sum(r) for r in L)
assert all(L[i][j]==L[a[i]][a[j]] for a in act for i in range(len(U)) for j in range(len(U)))
# For every pair U,Y the leaf integral of second-half tree factor is exactly
# |G| sum w, not merely bounded by two unrestricted kernel heights.
leaf=0
for u,y in product(U,repeat=2):
    assert sum(w[mul(inv(y[0]),action(u,g)[0])] for g in U)==len(G)*sum(w.values())
    leaf+=1
# Product, normalized TWO-link bridge with nonproduct invariant insertion.
# Its joint intermediate density is calculated via the two individual edge
# bridges, independently of the directly composed (L b L) coordinate kernel.
bmid=[2+int(hol(u)==1)+3*int(hol(u)==-1) for u in U]
K=mm(L,L); Kb=mm([[v*b for v,b in zip(row,bmid)] for row in L],L)
def increment(x,y):return mul(inv(x),y)
br={}
for x,y in product(G,repeat=2):
    ww=[w[increment(x,h)]*w[increment(h,y)] for h in G]; norm=sum(ww)
    br[x,y]=[F(z,norm) for z in ww]
    assert sum(br[x,y])==1
bridgecases=0
for j in range(len(U)):
    for k in range(len(U)):
        l1=br[U[j][0],U[k][0]];l2=br[U[j][1],U[k][1]]
        b=2+sum(l1[a]*l2[b]*(int(a==b)+3*int(G[a]==-G[b])) for a in range(8) for b in range(8))
        assert b*K[j][k]==Kb[j][k]
        bridgecases+=1

cases=0
for charge in (False,True):
    ch=[matter(g[0])*matter(g[1]) if charge else 1 for g in U]
    basis=[];seen=set()
    for j in range(len(U)):
        if j in seen:continue
        aim=[r[j] for r in act];orbit=set(aim);seen.update(orbit)
        if any(c!=1 for c,k in zip(ch,aim) if k==j):continue
        vec=[0]*len(U)
        for c,k in zip(ch,aim):vec[k]=c
        assert all([vec[q] for q in ac]==[c*v for v in vec] for c,ac in zip(ch,act))
        basis.append(vec)
    assert basis
    for t in (0,1,2):
        b=[(2+int(hol(u)==1))**t for u in U]
        v=[11 if hol(u)==1 else 4+int(hol(u)==-1) for u in U]
        Lw=[[z*f for z,f in zip(row,v)] for row in L]
        B=[[x*z for z in row] for x,row in zip(b,mm(Lw,L))]
        # Direct trace on neutral orbit basis.
        trace=sum(F(sum(x*y for x,y in zip(q,mv(B,q))),sqnorm(q)) for q in basis)
        # Distinct gauge-frame trace, retaining both halves on every tree edge.
        frame=sum(c*sum(b[j]*sum(z*L[k][ac[j]] for k,z in enumerate(Lw[j])) for j in range(len(U)))
                  for c,ac in zip(ch,act))
        assert frame==len(U)*trace
        upper=sum(b[j]*sum(Lw[j]) for j in range(len(U)))*max(w.values())*len(G)*sum(w.values())
        assert 0<=frame<=upper
        cases+=1

# Ranks and gauge center relations for actual periodized spatial incidence.
def rank2(rows):
    piv={}
    for row in rows:
        while row:
            b=row.bit_length()-1
            if b not in piv:piv[b]=row;break
            row^=piv[b]
    return len(piv)
def cubical(dims):
    pts=list(product(*(range(n) for n in dims)));idp={x:i for i,x in enumerate(pts)}
    def shift(x,i):
        y=list(x);y[i]=(y[i]+1)%dims[i];return tuple(y)
    def edge(x,i):return 1<<(3*idp[x]+i)
    def boundary(x,i,j):return edge(x,i)^edge(shift(x,i),j)^edge(shift(x,j),i)^edge(x,j)
    rows=[boundary(x,i,j) for x in pts for i,j in ((0,1),(0,2),(1,2))]
    cols={x:0 for x in pts}
    for x in pts:
        for i in range(3):
            cols[x]^=edge(x,i);cols[shift(x,i)]^=edge(x,i)
    assert rank2(cols.values())==len(pts)-1
    assert rank2(rows)==2*len(pts)-2
    assert all((a&b).bit_count()%2==0 for a in rows for b in cols.values())
    return len(rows)
rankcases=0
for dims in ((2,2,2),(2,3,4),(3,3,3),(4,4,4),(4,5,6),(6,6,6)):
    rankcases+=cubical(dims)

# Actual many-roster projectors with unequal homological sector weights;
# J independent X/Z observable pairs in each sector. Divide B_t numerator by 2^J.
weyl=0
for j in (1,2,3,4):
    D=2**j
    A=[[(-1)**((z&b).bit_count()) for b in range(D)] for z in range(D)]
    assert mm(A,tr(A))==diagvec([D]*D)
    for z,b in product(range(D),repeat=2):
        assert A[z][b]**2==1
        weyl+=1
    for T in ((0,),tuple(range(0,D,2)),tuple(b for b in range(D) if b.bit_count()<=1)):
        S=[[row[i] for i in T] for row in A]
        BT=mm(S,tr(S))
        assert mm(BT,BT)==[[D*v for v in r] for r in BT]
        for R in ((1,),tuple(range(0,D,2)),tuple(range(D))):
            M=[BT[i] for i in R]
            assert hs(M)==len(R)*len(T)*D
            for psi in ([q-2 for q in range(D)],[(-1)**q for q in range(D)]):
                assert sqnorm(mv(M,psi))<=len(R)*len(T)*D*sqnorm(psi)
            weyl+=1

# Directed shifts on the three-torus; after removal of N-1 links in i-tree,
# naive unordered independent pairs need a matching even for a two-cycle.
rng=Random(129456);match=0
for N in (2,3,4,6):
    pts=list(product(range(N),repeat=3));I={p:i for i,p in enumerate(pts)};V=len(pts)
    for d in pts[1:]:
        nxt=[I[tuple((p[a]+d[a])%N for a in range(3))] for p in pts]
        for axis in range(3):
            tree={I[p] for p in pts if all(p[b]==0 for b in range(3) if b!=axis) and p[axis]<N-1}
            assert len(tree)==N-1
            for mask in ((range(1<<V)) if N==2 else [rng.getrandbits(V) for _ in range(9)]):
                pref=[s for s in range(V) if mask>>s&1];pairs=[]
                for s in pref:
                    if s not in tree and nxt[s] not in tree:pairs.append((s,nxt[s]))
                used=set()
                for a,b in pairs:
                    if a not in used and b not in used:used.update((a,b))
                assert len(pref)-2*(N-1)<=len(pairs)<=3*(len(used)//2)
                match+=1

# Exact noncommuting two-projection localization under a commuting translation,
# independently including X which does not commute with either projector.
test=0
U=diagvec([1,1,-1,-1]); E=ident(4)
P=diagvec([1,0,1,0])
def sqmat(s,t):return [[F(i*j,s*s+t*t) for j in (s,t)] for i in (s,t)]
def pwr(A,n):
    R=ident(len(A))
    for _ in range(n):R=mm(R,A)
    return R
for a,b in ((1,2),(2,3),(3,4)):
    T=directsum(sqmat(a,b),sqmat(b,a))
    X=directsum([[a+2,1],[1,b+3]],[[b+3,2],[2,a+4]])
    assert mm(X,U)==mm(U,X) and mm(T,U)==mm(U,T) and mm(P,U)==mm(U,P) and mm(P,T)!=mm(T,P)
    for n,m in product((2,4,6),range(1,5)):
        A=mm(pwr(hd(E,U,-1),m),pwr(X,n//2))
        dp=hs(mm(hd(E,P,-1),A));dt=hs(mm(hd(E,T,-1),A))
        loss=hs(A)-hs(mm(P,mm(T,A)))
        assert loss==dt+hs(mm(hd(E,P,-1),mm(T,A)))
        assert 0<=loss<=2*dp+3*dt
        test+=1
# In the measured magnetic basis each electric-mask twist permutes signs.
# Use a translation-invariant mixed state with nonzero off-diagonal entries,
# not a dephased roster or traced nonzero stabilizer condition.
screen=0
for J in (2,3,4,5):
    dim=1<<J; states=range(dim)
    rot=lambda i:((i<<1)%dim)|(i>>(J-1))
    coeff=[3**(J-i.bit_count()) for i in states]
    Gram=[[coeff[i]*coeff[j]+int(i==j) for j in states] for i in states]
    Z=sum(Gram[i][i] for i in states)
    assert all(Gram[rot(i)][rot(j)]==Gram[i][j] for i,j in product(states,repeat=2))
    for B in range(1,dim):
        n=B.bit_count()
        good=lambda i:2*(i&B).bit_count()<n
        assert all(not good(i) or not good(i^B) for i in states)
        bad=sum(Gram[i][i] for i in states if not good(i))
        for d in range(J):
            g=list(states)
            for _ in range(d):g=[rot(i) for i in g]
            twist=sum(Gram[i][g[i]^B] for i in states)
            assert twist**2 <= 4*bad*Z
            screen+=1
# Every Fourier fiber counted equally, weighted Eulerian-support bound.
# Exact dual cube graph of girth 4: enumerate all 4096 edge words and identify
# simple cycles without a path-count approximation. Compare partition functions.
verts=range(8)
edges=[(i,i^(1<<j)) for i in verts for j in range(3) if i<(i^(1<<j))]
assert len(edges)==12
cspace=[];simple=[]
for a in range(1<<12):
    neigh=[[] for i in verts]
    for e,(v,w) in enumerate(edges):
        if a>>e&1:neigh[v].append(w);neigh[w].append(v)
    if any(len(row)%2 for row in neigh):continue
    cspace.append(a)
    if not a:continue
    active={v for v in verts if neigh[v]};hit=set()
    todo=[min(active)]
    while todo:
        v=todo.pop()
        if v in hit:continue
        hit.add(v);todo.extend(neigh[v])
    if hit==active and all(len(neigh[v])==2 for v in active):
        assert a.bit_count()>=4
        simple.append(a)
assert len(cspace)==32 and len(simple)==28
bset={0};ind=[]
for a in cspace:
    if a not in bset:bset|={x^a for x in bset};ind.append(a)
assert len(ind)==5
# Give every codeword three redundant generator bits; all Fourier fibers size 8.
gens=ind+ind[:3];counts={a:0 for a in cspace}
for B in range(1<<len(gens)):
    a=0
    for i,g in enumerate(gens):
        if B>>i&1:a^=g
    counts[a]+=1
assert set(counts.values())=={8}
for q in (F(1,20),F(1,25),F(1,50)):
    assert sum(q**a.bit_count() for a in cspace)<=prod(1+q**a.bit_count() for a in simple)
print(f"PASS {len(pins)} frozen source pins; {leaf} quaternion-group leaf integrals, {bridgecases} exact two-link bridge insertions, {cases} neutral/matter-character two-half trace sandwiches; {rankcases} cubical F2 rows, {weyl} Weyl measurement/list controls, {screen} parity-twisted positive-state translation checks, 256 preimages in 32 equal Fourier fibers and 32 Eulerian supports/28 simple cycles, {match} directed matching checks, {test} noncommuting double-projection checks.")
