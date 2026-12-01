"""Exact finite checks of tag restriction, periodic thick path cover,
and mixed short/tail word-root budgets. Not a physical lattice simulation."""
from fractions import Fraction as F
from itertools import product
import random
from collections import defaultdict
R=random.Random(143208)

# Even/odd signed exterior algebra with explicitly ordered original tags.
def add(a,b):
    c=dict(a)
    for I,v in b.items():
        c[I]=c.get(I,0)+v
        if not c[I]: del c[I]
    return c
def scale(a,s): return {I:v*s for I,v in a.items() if v*s}
def mul(a,b):
    c={}
    for I,v in a.items():
        for J,w in b.items():
            if I&J: continue
            parity=sum((J & ((1<<i)-1)).bit_count() for i in range(I.bit_length()) if I>>i&1)
            c=add(c,{I|J:v*w*(-1)**parity})
    return c
def restrict(a,m): return {I:v for I,v in a.items() if I&m==I}
def mm(A,B):
    n=len(A); C=[[{} for j in range(n)] for i in range(n)]
    for i,j,k in product(range(n),repeat=3): C[i][j]=add(C[i][j],mul(A[i][k],B[k][j]))
    return C
def ma(A,B): return [[add(a,b) for a,b in zip(x,y)] for x,y in zip(A,B)]
def ms(A,r): return [[scale(a,r) for a in row] for row in A]
def mr(A,m): return [[restrict(a,m) for a in row] for row in A]
def ident(n): return [[{0:F(1)} if i==j else {} for j in range(n)] for i in range(n)]
def mon(i,j,v):
    if i==j: return {}
    return {(1<<i)|(1<<j):v*(1 if i<j else -1)} if v else {}
def build_K(G,D,n,p):
    P=mm(G,D)
    Pd=[[P[i][j] if i==j else {} for j in range(n)] for i in range(n)]
    Po=[[P[i][j] if i!=j else {} for j in range(n)] for i in range(n)]
    T=ident(n); inv=ident(n)
    for k in range(1,p+1):
        T=mm(T,ms(Pd,-1)); inv=ma(inv,T)
    assert mm(T,Pd)==[[{} for j in range(n)] for i in range(n)]
    return mm(inv,Po)
count=0
for _ in range(100):
    n,p=3,2
    G=[[{0:F(R.randrange(-2,3),3)} for j in range(n)] for i in range(n)]
    D=[[{} for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i+1,n):
            a={}
            for u,v in product(range(p),repeat=2):
                a=add(a,mon(i*p+u,j*p+v,F(R.randrange(-3,4),5)))
            D[i][j],D[j][i]=a,scale(a,-1)
    K=build_K(G,D,n,p)
    for good in product([False,True],repeat=n):
        m=sum(((1<<p)-1)<<(p*i) for i,x in enumerate(good) if x)
        Dg=mr(D,m); K1=build_K(G,Dg,n,p)
        assert K1==mr(K,m)
        for i,j in product(range(n),repeat=2):
            Db=add(D[i][j],scale(Dg[i][j],-1))
            if Db: assert not (good[i] and good[j])
            assert add(Dg[i][j],Db)==D[i][j]
            if K1[i][j]: assert good[j]
        count+=1
print('tag restriction and exact bad-pair restoration:',count)

# Same monomial signed cancellations, retained by a genuine site restriction.
for _ in range(300):
    monomial=(1<<0)|(1<<3)
    vals=[F(R.randrange(-10,11),R.randrange(1,8)) for i in range(9)]
    m=R.randrange(16)
    a={}
    for v in vals: a=add(a,{monomial:v})
    b={}
    for v in vals: b=add(b,restrict({monomial:v},m))
    assert restrict(a,m)==b
# Negative control: two cancelling produced labels cannot be deleted by
# independent label-mask; a genuine monomial restriction deletes both or none.
assert add({3:F(1)},{3:F(-1)})=={} and add({3:F(1)}, {})!={}
print('common-monomial grouping, plus one independent-mask negative:',300)

# Periodic 4D lifted walk, exact thick support cover at integer sampling.
def dist(x,y,n): return max(min((u-v)%n,(v-u)%n) for u,v in zip(x,y))
def ball(x,a,n):
    return {tuple((u+v)%n for u,v in zip(x,d)) for d in product(range(-a,a+1),repeat=len(x))}
count=0
for _ in range(240):
    n=R.randrange(9,25); B=R.randrange(3,8); a=R.randrange(0,B//2+1)
    length=R.randrange(0,45); path=[tuple(R.randrange(n) for j in range(4))]
    for k in range(length):
        v=list(path[-1]); j=R.randrange(4); v[j]=(v[j]+R.choice([-1,1]))%n
        path.append(tuple(v))
    h=B//2; centers=path[::h]
    assert len(centers)*B<=B+3*length
    assert all(dist(x,y,n)<=B for x,y in zip(centers,centers[1:]))
    for i,x in enumerate(path):
        c=centers[i//h]
        assert dist(x,c,n)<=h
        # Exhaustive true local flag read collar when a small; all corners and
        # random interior sites for a=3 (metric triangle independent of d).
        points=ball(x,a,n) if a<=1 else {
            tuple((u+v)%n for u,v in zip(x,d))
            for d in list(product([-a,a],repeat=4))+
                [tuple(R.randrange(-a,a+1) for _ in range(4)) for k in range(12)]}
        assert all(dist(p,c,n)<=B for p in points)
    count+=1
print('periodic 4D thick-read walk cover:',count)

# Actual finite rooted mixed-word label envelope. 1D circle for cheap exhaustive
# words. A native factor t**B per one cover; all computations rational.
nsite=11; B=8; a=2; N=2; t=F(1001,1000); e=t**B
def path_at(i,d): return [(i+k)%nsite for k in range(d+1)]
def support(path):
    return { (i+k)%nsite for i in path for k in range(-a,a+1)}
def cover(path):
    h=B//2
    return len(path[::h])
labels=[]
for i in range(nsite):
    # fixed start/end and actual nonnegative weights
    for tail,d,w in [(False,1,F(1,5)),(False,2,F(1,7)),(True,5,F(1,101))]:
        path=path_at(i,d)
        labels.append((i,path[-1],tail,path,w,support(path)))
q_s=F(1,5)+F(1,7)
q_t=max(sum(w*e**cover(p) for i,j,b,p,w,s in labels if b and i==k) for k in range(nsite))
b_s=max(sum(w for i,j,b,p,w,s in labels if not b and o in s) for o in range(nsite))
b_t=max(sum(w*e**cover(p) for i,j,b,p,w,s in labels if b and o in s) for o in range(nsite))
Qs=q_s*t**(3*N); Qt=e*q_t; Q=Qs+Qt
bm=b_s*t**(3*N)+e*b_t
assert Q<1
count=0
for m in range(1,7):
    row=defaultdict(F); col=defaultdict(F); hit=defaultdict(F); trace_hit=defaultdict(F)
    def rec(word,weight):
        global count
        if len(word)==m:
            runs=0; prev=True; tail_count=0; cov=0; read=set()
            sp=[]
            for i,j,tail,p,w,s in word:
                read|=s
                if tail:
                    cov+=cover(p); tail_count+=1
                    if sp: cov+=cover(sp); sp=[]
                else:
                    if prev: runs+=1
                    sp+=p if not sp else p[1:]
                prev=tail
            if sp: cov+=cover(sp)
            assert runs<=tail_count+1
            # Chosen cover is connected along true shared endpoints.
            weighted=weight*e**cov
            row[word[0][0]]+=weighted; col[word[-1][1]]+=weighted
            for o in read:
                hit[o]+=weighted
                if word[-1][1]==word[0][0]: trace_hit[o]+=weighted
            count+=1
            return
        for label in labels:
            if not word or label[0]==word[-1][1]:
                rec(word+[label],weight*label[4])
    rec([],F(1))
    assert max(row.values())<=e*Q**m
    assert max(col.values())<=e*Q**m
    assert max(hit.values())<=e*m*bm*Q**(m-1)
    assert not trace_hit or max(trace_hit.values())<=e*m*bm*Q**(m-1)
print('mixed native row/column/root/trace words:',count)

# Fixed gate clears conversion; exact rational grouped power.
for _ in range(200):
    delta=F(R.randrange(1,100),100)
    qs=1-delta/4; qt=delta/8
    q=qs+qt
    assert q<=1-delta/8 and q<1
    C=F(R.randrange(1,15))
    m=1
    while C*q**m>=1: m+=1
    assert C*q**m<1
print('fixed native power margin:',200)

# Exact finite exponential-series partial-sum witness of the ordered-mark
# polynomial reserve. All x>=0, so truncated series gives a lower bound.
from math import factorial
for _ in range(400):
    L=R.randrange(0,180)
    xi=F(R.randrange(1,16),50)
    k=R.randrange(0,15)
    x=xi*L
    partial=sum(x**i/F(factorial(i)) for i in range(k+1))
    assert F(L**k)<=factorial(k)*xi**(-k)*partial
print('fixed-order mark polynomial reserve, exact series partial sum:',400)
