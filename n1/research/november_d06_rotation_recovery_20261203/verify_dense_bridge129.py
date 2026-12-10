"""Finite exact Gauss/Fock and Haar conditional-bridge tests, not estimates of IR physics."""
from fractions import Fraction as F
from itertools import product,combinations
from pathlib import Path
from hashlib import sha1
from math import prod
here=Path(__file__).resolve().parent
pins={
 'dense_annulus129.md':('', '7c0ccf958c34e7de3eb66174c03c8835722dbfbc'),
 'lift_mgf_candidate.md':('r107_research','e7c6b042fa24ed4d3bd7d59c7adb75302418b9c4'),
 'lift_mgf_review.md':('r107_research','3b8e8b80d4fd76eb71952dfc9c1ab4302b061a0e'),
 'electric_bernstein119.md':('r119_research','7d9e86587f766ce563a97d0278a525b7e9adea10'),
 'source_transfer_theorem.md':('r128_leads/flat_replay','75324f1cb1179284b54652d2eb2dc8f16e2087a5')}
for n,(part,digest) in pins.items():
    paths=[here/n,here.parent/part/n]
    if n=='source_transfer_theorem.md':
        paths.extend(a/'archive/dormant_routes/native_25_26/stage25_20261124'/n for a in here.parents)
    ok=False
    for p in paths:
        if p.is_file():
            b=p.read_bytes()
            if sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==digest:ok=True;break
    assert ok,(n,digest)

# Finite SU(2) subgroup Q8, positive nonconstant central half density, with
# original full link weight its exact convolution square (no continuum fitting).
G=[tuple(s*int(i==j) for j in range(4)) for i in range(4) for s in (1,-1)]
def mul(a,b):
    w,x,y,z=a;v,p,q,r=b
    return (w*v-x*p-y*q-z*r,w*p+x*v+y*r-z*q,w*q+y*v+z*p-x*r,w*r+z*v+x*q-y*p)
mt=[[G.index(mul(a,b)) for b in G] for a in G]
iv=[next(j for j in range(8) if mt[i][j]==0) for i in range(8)]
def m(*a):
    r=0
    for i in a:r=mt[r][i]
    return r
conj=lambda g,x:m(g,x,iv[g])
def tr(A):return sum(A[i][i] for i in range(len(A)))
def trans(A):return list(map(list,zip(*A)))
def mm(A,B):
    t=trans(B)
    return [[sum(x*y for x,y in zip(r,c)) for c in t] for r in A]
half=[35,5]+[4]*6; assert sum(half)==64
# Row-integral kernels including exactly one normalized Haar volume.
H=[[F(half[m(iv[x],y)],64) for y in range(8)] for x in range(8)]
K=mm(H,H)
Bcond={(y,z):[H[y][u]*H[u][z]/K[y][z] for u in range(8)] for y,z in product(range(8),repeat=2)}
assert all(sum(p)==1 for p in Bcond.values())
# Exact weight Cauchy for dyadic tilt interpolation and k(G) cancellation.
guard=0
for y,z in product(range(8),repeat=2):
    p=Bcond[y,z]
    for t in (1,2,3):
        a=[F(2**(t*(1-G[m(iv[y],u)][0]))) for u in range(8)]
        avg=sum(pi*v for pi,v in zip(p,a)); avg2=sum(pi*v*v for pi,v in zip(p,a))
        assert avg**2<=avg2
        assert avg2*K[y][z] <= max(H[i][z] for i in range(8))*sum(hu*v*v for hu,v in zip(H[y],a))
        guard+=1

# Physical 1-vertex loop: one link subject to TRUE conjugation Gauss with a
# nontrivial two-mode representation D_g. Site positive Fock matrices do not
# commute, gauge transform covariantly, and signed closure traces are retained.
D=[G[conj(g,2)][1] for g in range(8)]
assert all(D[m(a,b)]==D[a]*D[b] for a,b in product(range(8),repeat=2))
Fs=[[[4+x[0],x[1]],[x[1],6-x[0]]] for x in G]
def fD(A,d):
    return [[A[0][0],d*A[0][1]],[d*A[1][0],A[1][1]]]
assert all(Fs[conj(g,y)]==fD(Fs[y],D[g]) for g,y in product(range(8),repeat=2))
assert all(A[0][0]>0 and A[0][0]*A[1][1]>A[0][1]**2 for A in Fs)
assert any(mm(a,b)!=mm(b,a) for a,b in product(Fs,repeat=2))
idx=list(product(range(8),range(2)))
P=[[sum(F(int(conj(g,y)==x and a==b)*(D[g] if a==1 else 1),8) for g in range(8))
     for y,b in idx] for x,a in idx]
halfop=[[H[x][y]*int(a==b) for y,b in idx] for x,a in idx]
fop=[[Fs[x][a][b]*int(x==y) for y,b in idx] for x,a in idx]
assert mm(P,P)==P and mm(P,fop)==mm(fop,P) and mm(P,halfop)==mm(halfop,P)
X=mm(mm(halfop,fop),halfop)
def mpower(A,n):
    s=[[int(i==j) for j in range(len(A))] for i in range(len(A))]
    for _ in range(n):s=mm(s,A)
    return s
checks=neg=0
for ntime in (2,3):
    xp=mm(mpower(X,ntime),P)
    for b in ([1]*8,[3+g[0] for g in G],[int(g[0]<0) for g in G],[1+g[1]**2 for g in G]):
        expected=sum(xp[i][i]*b[u] for i,(u,a) in enumerate(idx)); summed=0
        conditional={(y,z):sum(x*t for x,t in zip(Bcond[y,z],b)) for y,z in product(range(8),repeat=2)}
        for word in product(range(8),repeat=ntime):
            Fw=Fs[word[0]]
            for t in range(1,ntime):Fw=mm(Fw,Fs[word[t]])
            prefix=prod(K[v][w] for v,w in zip(word,word[1:]))
            for g in range(8):
                z=conj(g,word[0]); y=word[-1]
                raw=Fw[0][0]+D[g]*Fw[1][1]
                neg+=int(raw<0)
                summed+=F(raw,8)*prefix*K[y][z]*conditional[y,z]
        assert summed==expected
        checks+=1
assert neg>0 # dropping signed Fock paths would not verify this identity.
# True three-dimensional face/temporal-edge incidence budget on arbitrary subsets.
inc=0
for N in (2,3,4,6):
    sites=list(product(range(N),repeat=3))
    sh=lambda x,i:tuple((v+(j==i))%N for j,v in enumerate(x))
    faces=[[(x,i),(sh(x,i),j),(sh(x,j),i),(x,j)] for x in sites for i,j in combinations(range(3),2)]
    from collections import Counter
    for typ in range(5):
        chosen=[f for j,f in enumerate(faces) if typ==0 or j%(typ+1)!=0]
        c=Counter(e for f in chosen for e in f)
        assert max(c.values())<=4 and len(c)<=4*len(chosen) and sum(c.values())==4*len(chosen)
        inc+=1
print(f'PASS {len(pins)} fixed physical pins; {guard} exact normalized half-bridge tilt bounds, {checks} original-vs-split Q8 Gauss/Fock traces with noncommuting factors and {neg} negative closure terms, {inc} independent spacetime plaquette-incidence budget fixtures.')
