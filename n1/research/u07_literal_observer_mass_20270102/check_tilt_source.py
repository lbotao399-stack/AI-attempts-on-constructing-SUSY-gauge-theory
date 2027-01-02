"""Exact finite sign/normalization diagnostics; not a replacement for the
native source or integrated analytic tilt bound."""
from fractions import Fraction as Q
from itertools import product

def mm(a, b):
    return [[sum((x*y for x,y in zip(row,col)),Q()) for col in zip(*b)] for row in a]
def tr(a): return [list(col) for col in zip(*a)]
def add(a,b): return [[x+y for x,y in zip(r,s)] for r,s in zip(a,b)]
def sc(z,a): return [[z*x for x in row] for row in a]
def ident(n): return [[Q(i==j) for j in range(n)] for i in range(n)]
def inv(a):
    n=len(a); b=[row[:] + e for row,e in zip(a,ident(n))]
    for i in range(n):
        j=next(j for j in range(i,n) if b[j][i])
        b[i],b[j]=b[j],b[i]
        p=b[i][i]; b[i]=[x/p for x in b[i]]
        for j in range(n):
            if j!=i:
                p=b[j][i]; b[j]=[a-p*c for a,c in zip(b[j],b[i])]
    return [row[n:] for row in b]
def ext(a,b):
    out={}
    for i,x in a.items():
        for j,y in b.items():
            if i&j: continue
            parity=sum((j&((1<<k)-1)).bit_count() for k in range((i.bit_length())) if i&(1<<k))%2
            out[i|j]=out.get(i|j,Q())+(-1)**parity*x*y
    return out
def row(v): return {1<<i:x for i,x in enumerate(v) if x}
def words(A,rows):
    n=len(A); e={0:Q(1)}
    for i in range(n):
        for j in range(i+1,n):
            e=ext(e,{0:Q(1),(1<<i)|(1<<j):A[i][j]})
    f={0:Q(1)}
    for r in rows:f=ext(f,row(r))
    return ext(f,e).get((1<<n)-1,Q())
C0=[[Q(x) for x in r] for r in [[0,-1,0,0],[1,0,0,0],[0,0,0,1],[0,0,-1,0]]]
def direct_sum(a,b):
    return [r+[Q()]*len(b) for r in a]+[[Q()]*len(a)+r for r in b]
def make_D(t):
    if t is None: return sc(Q(),ident(4))
    a=(1+ (1-t*t)/(1+t*t))/2; b=t/(1+t*t)
    return [[a,0,b,0],[0,a,0,b],[-b,0,a,0],[0,-b,0,a]]
C=direct_sum(C0,C0); n=len(C); I=ident(n)
assert mm(C,C)==sc(-1,I)
tests=0
for t,m in product([None,Q(0),Q(1,7),Q(2,3),Q(1),Q(4),Q(9,2)],[Q(1,11),Q(1,2),Q(7,8)]):
    D=direct_sum(make_D(t),make_D(Q(2,5)))
    assert mm(tr(D),C)==mm(C,D)
    assert add(D,tr(D))==sc(2,mm(D,tr(D)))
    A=add(sc(m,I),sc(1-m,D)); T=inv(A); K=mm(add(I,sc(-1,D)),T)
    assert add(K,tr(K))==sc(2*m,mm(K,tr(K)))
    M=mm(C,A); p=words(M,[])
    assert p>0
    signed_pairs=[]
    for i in range(n):
        u=[C[j][i] for j in range(n)]; v=I[i]
        raw=words(M,[u,v]); centered=(raw-p)/(1-m)
        expected=p*m*sum((q*q for q in K[i]),Q())
        assert raw==p*T[i][i]
        assert centered==expected>=0
        # Two left tags reverse sign; direct C^-1 contact is -p.
        cminus=sc(-1,C)
        contact=sum((u[j]*cminus[j][k]*v[k] for j in range(n) for k in range(n)),Q())
        assert contact==-1
        signed_pairs.append(centered)
        tests+=1
    assert signed_pairs[0]==signed_pairs[1]
    assert signed_pairs[2]==signed_pairs[3]
    assert signed_pairs[4]==signed_pairs[5]
    assert signed_pairs[6]==signed_pairs[7]
print(f"{tests} exact raw/centered row sign, contact, inverse and positivity diagnostics")
