"""Exact finite ingredients only, not a simulation of the Wilson thermal law."""
from fractions import Fraction as F
from hashlib import sha1
from itertools import product,combinations
from math import factorial,comb
from pathlib import Path
from random import Random
from collections import Counter
d=Path(__file__).resolve().parent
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
for rel,h in {
 'r127_research/transverse127.md':'7fcbf84750065b04351366451efb5d6a6115f372',
 'r127_research/transverse_review127.md':'40ce9bf41e55bc210cb3afcf7a11d5f165798968',
 'r126_research/transverse126.md':'52d875857ae6831d2d89666d80f4e6a7a3fdc942',
 'r127_leads/75324f1cb1179284b54652d2eb2dc8f16e2087a5.md':'75324f1cb1179284b54652d2eb2dc8f16e2087a5',
 'r127_leads/be98d82487246de323997d672db2f502a037ea08.md':'be98d82487246de323997d672db2f502a037ea08'}.items():read_pin(rel,h)
# Noncommutative Q8 (an SU(2) subgroup), scalar + i,j,k unit vectors.
unit=[(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)];Q=unit+[tuple(-a for a in x) for x in unit]
def inv(x):return (x[0],-x[1],-x[2],-x[3])
def mul(a,b):
    w,x,y,z=a;e,f,g,h=b
    return w*e-x*f-y*g-z*h,w*f+x*e+y*h-z*g,w*g-x*h+y*e+z*f,w*h+x*g-y*f+z*e
def chain(*args):
    a=unit[0]
    for x in args:a=mul(a,x)
    return a
rng=Random(128)
def sh(x,j,n,z=1):return x[:j]+((x[j]+z)%n[j],)+x[j+1:]
def allx(n):return product(*(range(i) for i in n))
def sq(U,x,j,k,n):return chain(U[x,j],U[sh(x,j,n),k],inv(U[sh(x,k,n),j]),inv(U[x,k]))
rows=0
for n in [(4,4,4),(6,6,6),(8,8,8),(4,6,8)]:
    U={(x,i):rng.choice(Q) for x in allx(n) for i in range(3)}
    R={(x,i):g for (x,i),g in U.items() if i==0 or x[0]==0};ps={}
    for x in allx(n):
        if x[0]==n[0]-1:continue
        for i in (1,2):
            p=ps[x,i]=sq(U,x,0,i,n)
            # p=A fresh B^-1 D^-1
            A=R[x,0];B=R[sh(x,i,n),0];D=R[x,i];q=sh(x,0,n),i
            assert q not in R;R[q]=chain(inv(A),p,D,B);rows+=1
    assert R==U and len(ps)==2*(n[0]-1)*n[1]*n[2]
# Spanning tree chart and plaquette conjugation on several 4D spacetime tori.
def tree_chart(n):
    U={(x,i):rng.choice(Q) for x in allx(n) for i in range(len(n))}
    id0=(0,)*len(n);g={id0:unit[0]};T=set()
    for x in allx(n):
        if x==id0:continue
        j=next(j for j in range(len(n)) if x[j]);y=sh(x,j,n,-1)
        T.add((y,j));g[x]=mul(g[y],U[y,j])
    R={(x,j):chain(g[x],u,inv(g[sh(x,j,n)])) for (x,j),u in U.items()}
    assert len(T)==len(g)-1 and all(R[e]==unit[0] for e in T)
    assert len(R)-len(T)==(len(n)-1)*len(g)+1
    for x in g:
        for i,j in combinations(range(len(n)),2):
            assert sq(R,x,i,j,n)==chain(g[x],sq(U,x,i,j,n),inv(g[x]))
for n in [(2,3,4,5),(4,4,4,3),(4,4,4,7)]:tree_chart(n)
# Exact PW total-degree entropies via generating coefficients and explicit compositions.
for a in range(1,7):
    counts=[1]+[0]*12
    for i in range(a):
        counts=[sum((j+1)**2*counts[k-j] for j in range(k+1)) for k in range(13)]
    for B in range(13):
        D=sum(counts[:B+1]);bnd=(3*(1+F(B,a))**3)**a
        assert D<=bnd
        if a<=3 and B<=7:
            assert D==sum(__import__('math').prod((j+1)**2 for j in w) for w in product(range(B+1),repeat=a) if sum(w)<=B)
# SU(2) tensor powers: multiplicities and χ1/2 convolution first coefficient.
s={0:1}
for a in range(13):
    assert all(n%2==a%2 and n<=a and m>=1 for n,m in s.items())
    assert s.get(0,0)==(comb(a,a//2)//(a//2+1) if a%2==0 else 0)
    if a==1: assert F(s[1],2*2)==F(1,4)
    nxt=Counter()
    for n,m in s.items():
        for q in (n-1,n+1):
            if q>=0:nxt[q]+=m
    s=nxt
# Onsite two-gluino color singlet occurs once: SU(2) adjoint weights -2,0,2, two spin modes.
weights=[-2,-2,0,0,2,2]
for p,expect in [(0,1),(1,0),(2,1)]:
    c=Counter(sum(q) for q in combinations(weights,p));assert c[0]-c[2]==expect
# Enumerate all simple closed four-edge words from one site; 3 unoriented squares per translated site.
for N in (6,8,10):
    n=(N,)*3; origin=(0,0,0); cycles=set()
    for steps in product(range(6),repeat=4):
        path=[origin]
        for i in steps:path.append(sh(path[-1],i//2,n,[1,-1][i%2]))
        if path[-1]==origin and len(set(path[:-1]))==4:
            cycles.add(tuple(sorted(tuple(sorted(e)) for e in zip(path,path[1:]))))
    assert len(cycles)==12 and len(cycles)*N**3//4==3*N**3
# Exact Bessel recurrence β(I_{k−1}−I_{k+1})=2k I_k over Taylor coefficients.
def B(k,n):
    j=(n-k)//2
    if n<k or (n-k)%2:return F(0)
    return F(1,2**n*factorial(j)*factorial(j+k))
bess=0
for k in range(1,21):
    for n in range(81):
        assert B(k-1,n-1)-B(k+1,n-1)==2*k*B(k,n);bess+=1
for n in range(8,1000):
    top=[k for k in range(n,0,-2) if 2*k>=n]
    assert 8*len(top)>=n
# Noncommuting mark and positive transfer: exact spectral midpoint normalization for rank-one weights.
for n in range(1,12):
    p=[F(1,3),F(2,3)];l=[F(2),F(5)];a=sum(x*y for x,y in zip(p,l))
    assert sum(x*y**n for x,y in zip(p,l))/sum(y**n for y in l)<=a/max(l)
print(f'PASS: 5 immutable inputs; {rows} noncommuting SU(2)-subgroup triangular plaquettes exactly inverted; 3 spacetime maximal-tree charts; finite PW entropy, onsite Gauss multiplicity, complete four-cycle shells; {bess} exact Bessel recurrence checks; midpoint inequalities.')
