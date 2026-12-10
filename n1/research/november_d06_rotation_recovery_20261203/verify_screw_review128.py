"""Independent exact finite controls of R128 actual electric midpoint arguments.
No Bessel asymptotics, analytical pressure bounds, or physical thermodynamic limit are certified by these tests.
"""
from pathlib import Path
from hashlib import sha1
from itertools import product,combinations
from math import comb,factorial,prod
from fractions import Fraction as F
from random import Random
from collections import Counter,defaultdict
r=Random(2329128)
base=Path(__file__).resolve().parents[1]
pins={
 'r127_leads/e43f6139774cd87ca54f764fa8f9705667c8726c.md':'e43f6139774cd87ca54f764fa8f9705667c8726c',
 'r127_leads/75324f1cb1179284b54652d2eb2dc8f16e2087a5.md':'75324f1cb1179284b54652d2eb2dc8f16e2087a5',
 'r127_leads/be98d82487246de323997d672db2f502a037ea08.md':'be98d82487246de323997d672db2f502a037ea08',
 'r127_research/transverse127.md':'7fcbf84750065b04351366451efb5d6a6115f372',
 'r127_research/transverse_review127.md':'40ce9bf41e55bc210cb3afcf7a11d5f165798968',
 'r126_research/transverse126.md':'52d875857ae6831d2d89666d80f4e6a7a3fdc942'}
# Reproduce source pins both in the flat committed packet and the round workspace.
def read_pin(rel, digest):
    here=Path(__file__).resolve().parent
    pinned={
      '75324f1cb1179284b54652d2eb2dc8f16e2087a5':'archive/dormant_routes/native_25_26/stage25_20261124/source_transfer_theorem.md',
      'e43f6139774cd87ca54f764fa8f9705667c8726c':'n1/research/continuum_20261124/all_slab_majorana_transfer.md',
      'f2f17d338387bba7ef075c905fcffe116fae9151':'n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/strict_subpole_mass_derivatives/input/critical_mass_subpole_signed_chessboard.md',
      'be98d82487246de323997d672db2f502a037ea08':'source_pin_all_ap_reflection_be98.md'}
    paths=[here/Path(rel).name,here.parent/rel]
    if digest in pinned:
        path=pinned[digest]
        paths += [here/Path(path).name]+[root/path for root in here.parents]
    for p in paths:
        if not p.is_file():continue
        raw=p.read_bytes()
        # Connector SHA-named historical caches may contain one added newline.
        options=[raw]+([raw[:-1]] if p.name==digest+'.md' and raw.endswith(b'\n') else [])
        for b in options:
            if sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==digest:return b
    raise AssertionError(f'missing or mismatched pinned source: {rel} @ {digest}')
read_pin('r128_research/screw128.md','fa338596c6254e23c0c4b3b6bfc5e9ac7d80f94c')
for p,h in pins.items():read_pin(p,h)
def links(ns):
    for x in product(*(range(n) for n in ns)):
        for i,n in enumerate(ns):
            y=tuple((a+1)%ns[j] if j==i else a for j,a in enumerate(x))
            yield (x,i,y)
def shift(x,i,ns):
    return tuple((a+1)%ns[j] if j==i else a for j,a in enumerate(x))
# Tree counts; one arbitrary spatial shape and even/odd temporal lengths.
def tree(ns):
    root=(0,)*len(ns);rootset={root}
    es=list(links(ns));inc=defaultdict(list)
    for x,i,y in es:inc[x].append((y,(x,i,y)));inc[y].append((x,(x,i,y)))
    parent={}; todo=[root]
    while todo:
        x=todo.pop()
        for y,e in inc[x]:
            if y not in rootset:
                rootset.add(y);parent[y]=(x,e);todo.append(y)
    assert len(rootset)==prod(ns) and len(parent)==prod(ns)-1
    assert len(es)-len(parent)==(len(ns)-1)*prod(ns)+1
    return root,parent,es
for ns in [(6,6,6),(6,6,6,3),(6,6,6,4),(6,6,6,7),(4,5,7,9)]:tree(ns)
# Actual Haar-coordinate triangular inversion using exact noncommuting unit quaternions.
def mul(a,b):
    w,x,y,z=a;W,X,Y,Z=b
    return (w*W-x*X-y*Y-z*Z,w*X+x*W+y*Z-z*Y,w*Y-x*Z+y*W+z*X,w*Z+x*Y-y*X+z*W)
def inv(a):return(a[0],-a[1],-a[2],-a[3])
def Q(a):return (0,)+tuple(a)
one=(1,0,0,0)
palette=[tuple((1 if j==i else 0)*s for j in range(4)) for i in range(4) for s in (1,-1)]
palette += [(F(3,5),F(4,5),0,0),(F(5,13),0,F(12,13),0),(F(-7,25),0,0,F(24,25))]
def cprod(*args):
    x=one
    for a in args:x=mul(x,a)
    return x
ns=(3,3,3);root,parents,es=tree(ns)
N=len(es); count=0
for rep in range(20):
    U={e:r.choice(palette) for e in es};g={root:one}
    def getg(x):
        if x not in g:
            a,e=parents[x];u=U[e];g[x]=mul(getg(a),u if e[0]==a else inv(u))
        return g[x]
    V={e:cprod(getg(x),U[e],inv(getg(y))) for e in es for x,i,y in [e]}
    assert all(V[e]==one for a,e in parents.values())
    for e in es:
        x,i,y=e;assert U[e]==cprod(inv(g[x]),V[e],g[y]);count+=1
    # Fock adjoint one-particle color frame transforms by a genuine unitary action;
    # the full exterior-space norm follows from unitary exterior powers.
    for x in g:
        a=(r.randint(-10,10),r.randint(-10,10),r.randint(-10,10))
        b=cprod(g[x],Q(a),inv(g[x]))
        assert b[0]==0 and sum(i*i for i in b[1:])==sum(i*i for i in a)
    # Independent open axial plaquettes as genuine triangular coordinates.
    U1={(x,i):U[e] for e in es for x,i,y in [e]}
    pl=[]
    for j in (1,2):
        for x in product(*(range(n) for n in ns)):
            if x[0]==ns[0]-1:continue
            y=shift(x,0,ns);z=shift(x,j,ns)
            pl.append((x,j,cprod(U1[x,0],U1[y,j],inv(U1[z,0]),inv(U1[x,j]))))
    assert len(pl)==2*(ns[0]-1)*ns[1]*ns[2]
    V1={(x,i):u for (x,i),u in U1.items() if i==0 or x[0]==0}
    for x,j,p in pl:
        y=shift(x,0,ns);z=shift(x,j,ns);assert (y,j) not in V1
        V1[y,j]=cprod(inv(V1[x,0]),p,V1[x,j],V1[z,0])
        assert V1[y,j]==U1[y,j]
    assert V1==U1
# PW diagonal dimension counting by exact compositions; normalized SU(2) block trace inverse.
def dim(L,b):
    d=0
    for n in product(range(b+1),repeat=L):
        if sum(n)<=b:
            assert prod((x+1)**2 for x in n)*L**(2*L)<=(L+b)**(2*L)
            d+=prod((x+1)**2 for x in n)
    assert d*L**(2*L)<=comb(L+b,L)*(L+b)**(2*L)
for L,b in product(range(1,5),range(8)):dim(L,b)
# Positive tensor-character multiplicities and independent Bessel power coefficients.
# chi_n * chi_1 = chi_{n-1}+chi_{n+1}; each eigenvalue coefficient divides by n+1.
m={0:1};cc=0
for a in range(23):
    for n in range(a+2):
        k=m.get(n,0)
        closed=(comb(a,(a-n)//2)-comb(a,(a-n)//2-1) if (a-n)%2==0 and 0<=n<=a and (a-n)//2>0 else (1 if n==a else 0))
        assert k==closed
        pw=F(k,(n+1)*2**a*factorial(a))
        q=(a-n)//2
        bess=(F(1,2**a*factorial(q)*factorial(n+q+1)) if a>=n and (a-n)%2==0 else 0)
        assert pw==bess;cc+=1
    q=defaultdict(int)
    for n,k in m.items():
        q[n+1]+=k
        if n>0:q[n-1]+=k
    m=q
# Actual local spin coupling combinatorics with ≤4 Taylor degrees.
# Tiny edge subgraphs for no Fock; all nontrivial integer degrees excluded by cost/leaf.
ns=(6,6,6)
x=(0,0,0);nbs=[shift(x,i,ns) for i in range(3)];part={x,*nbs,*[shift(a,i,ns) for a in nbs for i in range(3)]}
eds=[(a,i,b) for a,i,b in links(ns) if a in part and b in part]
cycles=0
for q in range(1,5):
    for ee in combinations(eds,q):
        d=Counter(v for a,i,b in ee for v in [a,b])
        if any(t==1 for t in d.values()):continue
        assert q==4 and len(d)==4 and set(d.values())=={2}
        axes=Counter(i for a,i,b in ee)
        assert sorted(axes.values())==[2,2]
        cycles+=1
assert cycles==3
# At p=2, distinct-site gauge singlets forbidden; same site adjoint×adjoint invariant δ
# leaves one independent antisymmetric spin pair. Linear equations from the actual spin-1
# infinitesimal generators acting on the antisymmetric two-particle 6-mode space.
pairs=list(combinations(range(6),2));idx={p:i for i,p in enumerate(pairs)}
def epsilon(i,j,k):
    if len({i,j,k})<3:return 0
    return (-1)**sum(a>b for a,b in ((i,j),(i,k),(j,k)))
mat=[]
for k in range(3):
    G=[[0]*15 for _ in pairs]
    for col,(a,b) in enumerate(pairs):
        for which,v in enumerate((a,b)):
            for u in range(6):
                if u//3!=v//3:continue
                m=epsilon(k,u%3,v%3)
                p=(u,b) if which==0 else (a,u)
                if p[0]==p[1]:continue
                G[idx[tuple(sorted(p))]][col]+=m*(1 if p[0]<p[1] else -1)
    mat+=G
def rank(M):
    A=[list(map(F,rr)) for rr in M];R=0
    for c in range(len(A[0])):
        a=next((i for i in range(R,len(A)) if A[i][c]),None)
        if a is None:continue
        A[a],A[R]=A[R],A[a];f=A[R][c];A[R]=[v/f for v in A[R]]
        for i in range(R+1,len(A)):
            f=A[i][c];A[i]=[u-f*v for u,v in zip(A[i],A[R])]
        R+=1
    return R
assert rank(mat)==14
onsite=[int(b==a+3) for a,b in pairs]
assert all(sum(x*y for x,y in zip(row,onsite))==0 for row in mat) and sum(onsite)==3
# Exact noncommuting finite positive compression with rational rotated projections.
# X=diag(lambda_i); choose two orthonormal columns of a rational orthogonal matrix.
for trial in range(40):
    O=[[F(int(i==j)) for j in range(3)] for i in range(3)]
    for k,l in [(0,1),(0,2),(1,2)]:
        s,t=r.choice([(F(3,5),F(4,5)),(F(5,13),F(12,13)),(F(15,17),F(-8,17))])
        O[k],O[l]=[s*x+t*y for x,y in zip(O[k],O[l])],[-t*x+s*y for x,y in zip(O[k],O[l])]
    lam=[F(r.randint(1,20),r.randint(1,10)) for _ in range(3)]
    m=max(lam); n=r.randint(2,7)
    # Noncommuting P: trace(P X^n) and single-measurement probability.
    w=[sum(O[i][j]**2 for j in (0,1)) for i in range(3)]
    a=sum(x*y**n for x,y in zip(w,lam));b=sum(x*y for x,y in zip(w,lam))
    assert a/sum(y**n for y in lam)<=b/m
    Y=[[sum(lam[k]*O[k][i]*O[k][j] for k in range(3)) for j in range(2)] for i in range(2)]
    Z=[[F(int(i==j)) for j in range(2)] for i in range(2)]
    for _ in range(n):Z=[[sum(Z[i][k]*Y[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
    assert Z[0][0]+Z[1][1]<=a
print(f'PASS {len(pins)} input blobs; 5 finite tree sizes; {count} noncommuting exact tree reconstruction and adjoint vector norms, 20 triangular plaquette charts; 32 PW dimension controls; {cc} tensor power/Bessel coefficient identities; {cycles} distinct plaquette cycles and exact local pair invariant rank 14; 40 noncommuting projection/compression controls.')
