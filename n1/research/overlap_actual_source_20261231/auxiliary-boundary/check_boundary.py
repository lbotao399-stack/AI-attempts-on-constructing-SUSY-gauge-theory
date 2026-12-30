#!/usr/bin/env python3
"""Exact finite diagnostic independent of Lean (no random FP arithmetic).
SU(2) represented by integer quaternion numerators / 2 for the 24 Hurwitz
units. Site arithmetic is literal periodic doubled lattice geometry.
This tests mutations, not a substitute for all-N Lean or physical RP."""
from itertools import product, permutations
from collections import Counter
from functools import lru_cache
import hashlib

I = (2, 0, 0, 0)
UNITS = tuple(tuple(2*s if j == k else 0 for j in range(4))
              for k in range(4) for s in (-1, 1)) + tuple(product((-1, 1), repeat=4))
assert len(set(UNITS)) == 24

@lru_cache(None)
def mul(q,r):
    a,b,c,d=q; e,f,g,h=r
    t=(a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,
       a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
    assert all(v%2 == 0 for v in t), (q,r,t)
    return tuple(v//2 for v in t)
def inv(q):
    return (q[0],-q[1],-q[2],-q[3])
assert all(mul(q,inv(q)) == I for q in UNITS)
assert all(mul(q,r) in UNITS for q in UNITS for r in UNITS)
def hop(x,i,m,s=1):
    return tuple((t+s)%m if j==i else t for j,t in enumerate(x))
def refl(x,a,m):
    return tuple((-t)%m if j==a else t for j,t in enumerate(x))
def refl_link(e,a,m,omit_shift=False):
    x,i=e
    return ((hop(refl(x,a,m),a,m,-1) if i==a and not omit_shift else refl(x,a,m)),i)
def refl_face(p,a,m):
    x,i,j=p
    return ((hop(refl(x,a,m),a,m,-1) if a in (i,j) else refl(x,a,m)),i,j)
def tag(e,a,N,omit_wrap=False):
    x,i=e; t=x[a]
    if i!=a and (t==N or (t==0 and not omit_wrap)): return 'B'
    return 'P' if t<N else 'M'
def ftag(p,a,N,omit_wrap=False):
    x,i,j=p
    t=x[a]
    if a not in (i,j) and (t==N or (t==0 and not omit_wrap)): return 'B'
    return 'P' if t<N else 'M'
SWAP={'B':'B','P':'M','M':'P'}
def edges(p,m):
    x,i,j=p
    return (x,i),(hop(x,i,m),j),(x,j),(hop(x,j,m),i)
def plaquette(U,p,m):
    A,B,C,D = map(U,edges(p,m))
    return mul(mul(A,B),inv(mul(C,D)))

@lru_cache(maxsize=1<<18)
def gauge(N,e):
    # deterministic noncommutative, nonconstant assignment.
    x,i=e
    h=hashlib.sha256(bytes((N,i,*x))).digest()
    return UNITS[int.from_bytes(h[:2],'little')%24]

def adj(q):
    # Real 3x3 adjoint in the fixed imaginary quaternion basis. For all
    # Hurwitz units each numerator is even; entries are integer.
    cols=[]
    for j in range(3):
        e=tuple(2 if k==j+1 else 0 for k in range(4))
        v=mul(mul(q,e),inv(q))
        assert v[0]==0 and all(t%2==0 for t in v[1:])
        cols.append(tuple(t//2 for t in v[1:]))
    return tuple(zip(*cols))
def matmul(A,B):
    return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(3))
                       for j in range(3)) for i in range(3))
def tr(A): return tuple(zip(*A))

# Exhaust all roots N=1,2,3,4; larger N=6 sample complete normal times
# and several fixed tangent coordinate profiles (periodic edges included).
counts=Counter()
kills={}
for N in (1,2,3,4,6):
    m=2*N
    U=lambda e:gauge(N,e)
    for a in range(4):
        if N<=4:
            roots=product(range(m),repeat=4)
        else:
            roots=(tuple(t if j==a else ((r+j*3)%m) for j in range(4))
                   for t in range(m) for r in range(m))
        UR=lambda e: (inv(U(refl_link(e,a,m))) if e[1]==a else U(refl_link(e,a,m)))
        UR_bad=lambda e: U(refl_link(e,a,m))
        fcounts=Counter()
        for x in roots:
            for i in range(4):
                e=(x,i); er=refl_link(e,a,m)
                assert refl_link(er,a,m)==e
                assert tag(er,a,N)==SWAP[tag(e,a,N)]
                if tag(e,a,N)=='B':
                    assert er==e and UR(e)==U(e)
                counts['link']+=1
            for i,j in permutations(range(4),2):
                p=(x,i,j); s=ftag(p,a,N); es=edges(p,m)
                assert all(tag(e,a,N) in ('B',s) for e in es)
                pr=refl_face(p,a,m)
                assert refl_face(pr,a,m)==p and ftag(pr,a,N)==SWAP[s]
                v=plaquette(U,pr,m); vr=plaquette(UR,p,m)
                if a in (i,j):
                    k=U((pr[0],a))
                    assert vr==mul(mul(inv(k),inv(v)),k)
                else:
                    assert vr==v
                assert vr[0]==v[0] # real matrix trace exactly quaternion numerator
                counts['plaquette']+=1
                if i<j:
                    fcounts[s]+=1
                sb=ftag(p,a,N,True)
                if any(tag(e,a,N,True) not in ('B',sb) for e in es):
                    kills.setdefault('omit second boundary', (N,a,p))
                if tag(refl_link(es[0],a,m,True),a,N)!=SWAP[tag(es[0],a,N)]:
                    kills.setdefault('omit normal root shift',(N,a,p))
                if plaquette(UR_bad,p,m)!=vr:
                    kills.setdefault('omit normal inversion',(N,a,p))
                if a in (i,j) and vr!=inv(v):
                    kills.setdefault('omit conjugation',(N,a,p))
            if x[a] in (N-1,m-1) and x[a]%2==1:
                # These are exactly the odd-root coarse crossing pairs.
                e=(x,a); e2=(hop(x,a,m),a)
                assert refl_link(e2,a,m)==e and refl_link(e,a,m)==e2
                assert {tag(e,a,N),tag(e2,a,N)}=={'P','M'}
                counts['crossing']+=1
        n=fcounts.total()
        assert n>0
        if N<=4:
            assert n==6*m**4 and fcounts['B']==6*m**3
            assert fcounts['P']==fcounts['M']
        if fcounts['B']>0:
            # Formal exponent/multiplicity check: a duplicate slab factor
            # is a duplicate elementary face, irrespective of numeric weight.
            assert n+fcounts['B']!=n
            kills.setdefault('duplicate boundary factors',(N,a,dict(fcounts)))
        # exact full product decomposition checks of nonconstant trace
        # multiset on N=1/2. Each factor representation is beta trace/2
        # in the exponent plus exactly one c(trace) multiplier.
        if N in (1,2):
            ps=[(x,i,j) for x in product(range(m),repeat=4)
                              for i in range(4) for j in range(i+1,4)]
            full=Counter(plaquette(U,p,m)[0] for p in ps)
            pieces={s:Counter(plaquette(U,p,m)[0] for p in ps if ftag(p,a,N)==s)
                    for s in ('B','P','M')}
            assert full==pieces['B']+pieces['P']+pieces['M']
            assert pieces['M']==Counter(plaquette(UR,p,m)[0] for p in ps if ftag(p,a,N)=='P')
            assert full!=pieces['B']+pieces['B']+pieces['P']+pieces['M']
            counts['full product trace multisets']+=1

for q,r in product(UNITS,repeat=2):
    A=adj(q); B=adj(r)
    mid=adj(mul(q,inv(r)))
    wrap=adj(mul(inv(r),q))
    assert mid==matmul(A,tr(B)) and wrap==matmul(tr(B),A)
    counts['cross color matrix']+=2
    if mid!=matmul(A,B):
        kills.setdefault('wrong reversed transporter',(q,r))
    if mid!=matmul(A,tr(A)):
        kills.setdefault('replace varying half by same transporter',(q,r))
    if wrap!=mid:
        kills.setdefault('swap periodic crossing order',(q,r))

print('exact checks:',dict(counts))
for name, witness in kills.items():
    print('KILLED',name,witness)
assert len(kills)==8, kills
print('PASS (finite exact diagnostics, no heat/mass or RP claim)')
