"""Exact finite Wick/sign, connected graph and signed Laurent checks.
Not a numerical simulation or formalization of the physical lattice law.
"""
from fractions import Fraction as F
from itertools import product, combinations
from math import prod
import random
rng=random.Random(143208274)

def mat_inv(A):
    n=len(A);B=[list(row)+[F(i==j) for j in range(n)] for i,row in enumerate(A)]
    for i in range(n):
        k=next((k for k in range(i,n) if B[k][i]),None)
        if k is None:return None
        B[i],B[k]=B[k],B[i]
        t=B[i][i];B[i]=[v/t for v in B[i]]
        for j in range(n):
            if i!=j:
                t=B[j][i];B[j]=[v-t*w for v,w in zip(B[j],B[i])]
    return [r[n:] for r in B]
def pairings(xs):
    if not xs:
        yield (),1;return
    a=xs[0]
    for j in range(1,len(xs)):
        b=xs[j]
        for pairs,sign in pairings(xs[1:j]+xs[j+1:]):
            yield ((a,b),)+pairs,sign*(-1 if (j-1)%2 else 1)
def pf_occ(S,ls):
    return sum((sgn*prod(S[ls[i]][ls[j]] for i,j in pp)
                for pp,sgn in pairings(tuple(range(len(ls))))),F(0))
def components(pp,vs):
    adj=[set() for _ in range(3)]
    for i,j in pp:
        a,b=vs[i],vs[j]
        adj[a].add(b);adj[b].add(a)
    seen=set();out=[]
    for i in range(3):
        if i in seen:continue
        s={i};todo=[i]
        while todo:
            a=todo.pop()
            for b in adj[a]-s:s.add(b);todo.append(b)
        seen|=s;out.append(frozenset(s))
    return frozenset(out)
SELF=frozenset((frozenset((0,1)),frozenset((2,))))
CONN=frozenset((frozenset((0,1,2)),))
graphcount=0
for a,b,m in product((1,3),(1,3),(2,4)):
    vs=[0]*a+[1]*b+[2]*m
    counts={SELF:0,CONN:0}
    for pp,s in pairings(tuple(range(len(vs)))):
        cc=components(pp,vs)
        assert cc in counts
        counts[cc]+=1;graphcount+=1
        if cc==SELF:
            split=a+b
            # Matchings keep contiguous occurrence blocks in their own order.
            po=tuple((i,j) for i,j in pp if i<split)
            pq=tuple((i-split,j-split) for i,j in pp if i>=split)
            so=dict(pairings(tuple(range(split))))[po]
            sq=dict(pairings(tuple(range(m))))[pq]
            assert s==so*sq
    if a==b==1:assert (counts[SELF],counts[CONN])==((1,2) if m==2 else (3,12))

pfchecks=0
for m in (2,4):
    for _ in range(250):
        n=6
        S=[[F(0) for _ in range(n)] for _ in range(n)]
        for i,j in combinations(range(n),2):S[i][j]=F(rng.randint(-5,5),3);S[j][i]=-S[i][j]
        a,b,*Q=[rng.randrange(n) for _ in range(m+2)]
        x=S[a][b]*pf_occ(S,Q)
        for i,j in combinations(range(m),2):
            rest=[q for k,q in enumerate(Q) if k not in (i,j)]
            x+=(-1)**(i+j)*(S[a][Q[i]]*S[b][Q[j]]-S[a][Q[j]]*S[b][Q[i]])*pf_occ(S,rest)
        # zero-based i+j has same parity as one-based i+j.
        assert x==pf_occ(S,[a,b]+Q)
        pfchecks+=1

def mul(a,b):
    c={}
    for i,x in a.items():
        for j,y in b.items():
            if i&j:continue
            inv=sum((j&((1<<q)-1)).bit_count() for q in range(i.bit_length()) if i>>q&1)
            k=i|j;c[k]=c.get(k,F(0))+(-1 if inv%2 else 1)*x*y
    return {k:v for k,v in c.items() if v}
def scale(a,z):return {k:v*z for k,v in a.items() if v*z}
def add(a,b):
    c=a.copy()
    for k,v in b.items():c[k]=c.get(k,F(0))+v
    return {k:v for k,v in c.items() if v}
def exp_nil(a,maxd):
    t={0:F(1)};v=t
    for k in range(1,maxd+1):
        t=scale(mul(t,a),F(1,k))
        if not t:break
        v=add(v,t)
    return v
def word(ls):
    a={0:F(1)}
    for j in ls:a=mul(a,{1<<j:F(1)})
    return a
def eprod(xs):
    a={0:F(1)}
    for b in xs:a=mul(a,b)
    return a
def berezin(a,base,n):
    mask=(1<<n)-1
    out={k^mask:v/base[mask] for k,v in mul(base,a).items() if k&mask==mask}
    return out

berez=extchecks=0
for n in (4,6,8,10):
    for _ in range(4):
        while True:
            A=[[F(0) for _ in range(n)] for _ in range(n)]
            for i,j in combinations(range(n),2):A[i][j]=F(rng.randint(-4,4),3);A[j][i]=-A[i][j]
            S=mat_inv(A)
            if S is not None:break
        base=exp_nil({(1<<i)|(1<<j):-A[i][j] for i,j in combinations(range(n),2) if A[i][j]},n//2)
        for a,b,m in product((1,3),(1,3),(2,4)):
            k=a+b+m
            for mode in (0,1):
                ls=rng.sample(range(n),k) if mode and k<=n else [rng.randrange(n) for _ in range(k)]
                aa,bb,qq=ls[:a],ls[a:a+b],ls[a+b:]
                exact=berezin(word(ls),base,n).get(0,F(0))
                selfv=F(0);cross=F(0)
                vs=[0]*a+[1]*b+[2]*m
                for pairs,sgn in pairings(tuple(range(k))):
                    val=sgn*prod(S[ls[i]][ls[j]] for i,j in pairs)
                    if components(pairs,vs)==SELF:selfv+=val
                    else:cross+=val
                assert selfv==pf_occ(S,aa+bb)*pf_occ(S,qq)
                assert selfv+cross==exact
                berez+=1
                # Actual source product (ζ_r O_r)(ζ_s O_s)(−θζ_t Q):
                # external order theta,zeta_r,zeta_s,zeta_t as in (1).
                th,zr,zs,zt=n,n+1,n+2,n+3
                left=eprod([word([zr]+aa),word([zs]+bb),scale(word([th,zt]+qq),-1)])
                right=word([th,zr,zs,zt]+ls)
                assert left==right
                ext=berezin(left,base,n).get(sum(1<<i for i in (th,zr,zs,zt)),F(0))
                assert ext==exact
                extchecks+=1

# Synthetic finite support-word graph. A and B are actual computed row
# and marked-root absolute budgets; cycles/loops keep all labels.
net=0
for _ in range(350):
    a,b,m=rng.choice(list(product((1,3),(1,3),(2,4))))
    vs=[0]*a+[1]*b+[2]*m
    con=[pp for pp,s in pairings(tuple(range(len(vs)))) if components(pp,vs)==CONN]
    pp=rng.choice(con);edges=[(vs[i],vs[j]) for i,j in pp]
    n=3;e=len(edges);root=rng.randrange(n);cut=rng.randrange(1,9)
    vals=[];lens=[];hits=[];A=[];B=[]
    for u,v in edges:
        w={};ell={};h={}
        for i,j,k in product(range(n),range(n),range(2)):
            key=(i,j,k);w[key]=F(rng.randint(0,4),7);ell[key]=rng.randrange(5)
            h[key]=(root in (i,j) or rng.randrange(8)==0)
        p={key:w[key]*2**ell[key] for key in w}
        A.append(max(max(sum(p[i,j,k] for j,k in product(range(n),range(2))) for i in range(n)),
                     max(sum(p[i,j,k] for i,k in product(range(n),range(2))) for j in range(n))))
        B.append(sum(p[key] for key in p if h[key]))
        vals.append(w);lens.append(ell);hits.append(h)
    lhs=F(0);tail=F(0)
    for xs in product(range(n),repeat=3):
        for ks in product(range(2),repeat=e):
            keys=[(xs[u],xs[v],ks[j]) for j,(u,v) in enumerate(edges)]
            if root not in xs and not any(hits[j][key] for j,key in enumerate(keys)):continue
            w=prod(vals[j][key] for j,key in enumerate(keys))
            lhs+=w
            if sum(lens[j][key] for j,key in enumerate(keys))>=cut:tail+=w
    rhs=3*prod(A)+sum(B[j]*prod(A[k] for k in range(e) if k!=j) for j in range(e))
    assert lhs<=rhs and tail<=rhs/F(2**cut)
    net+=1

grade=0
ordinary=((1,1),(-1,0));qt=((2,2),(0,0),(0,1),(-2,0))
for x,y,z in product(ordinary,ordinary,qt):
    p=x[0]+y[0]+z[0];k=x[1]+y[1]+z[1]
    assert k>=p
    eps=F(1,7)
    if p>=-2:assert eps**(p+3)*eps**(-p)==eps**3
    else:assert eps**(-p)<=eps**3
    for N in range(9):
        assert eps**(N-p+max(k-N,0))==eps**(max(N,k)-p)<=1
        grade+=1
# Cross cancellation negative control: four identical row slots arranged
# so separate self product nonzero but total Wick zero.
S=[[F(0),F(1)],[-F(1),F(0)]]
ls=[0,1,0,1]
assert pf_occ(S,ls)==0 and S[0][1]*S[0][1]!=0
print("matching graph parity/sign",graphcount,"four/six Pf",pfchecks)
print("normalized Berezin all row types",berez,"external signs",extchecks)
print("rooted connected network/long tail",net,"signed Laurent/mean grade",grade,"negative control 1")
