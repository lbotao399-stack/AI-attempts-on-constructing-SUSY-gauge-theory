#!/usr/bin/env python3
"""Exact finite controls of all-site clover restriction and Pauli-block gate.
No numerical simulation of the physical Wilson inverse or prescribed radius.
"""
from fractions import Fraction as F
from itertools import product, combinations
from collections import defaultdict, deque
from random import Random
R=Random(143208)
pairs=list(combinations(range(4),2))

# Actual four oriented clover loops at each periodic fine site.
def step(x,i,sgn,n):
    y=list(x); y[i]=(y[i]+sgn)%n; return tuple(y)
def path(x,steps,n):
    y=x; out=[]
    for i,sgn in steps:
        if sgn>0:
            out.append((y,i,sgn)); y=step(y,i,1,n)
        else:
            y=step(y,i,-1,n); out.append((y,i,sgn))
    assert y==x
    return out
def clover(x,i,j,n):
    directions=[[(i,1),(j,1),(i,-1),(j,-1)],
                [(j,1),(i,-1),(j,-1),(i,1)],
                [(i,-1),(j,-1),(i,1),(j,1)],
                [(j,-1),(i,1),(j,1),(i,-1)]]
    out=defaultdict(int)
    for ds in directions:
        for y,a,sgn in path(x,ds,n): out[y,a]+=sgn
    return {e:c for e,c in out.items() if c}
def plus(a,b,sgn=1):
    d=dict(a)
    for e,c in b.items():
        d[e]=d.get(e,0)+sgn*c
        if not d[e]: del d[e]
    return d
def divergence(c,n):
    d=defaultdict(int)
    for (x,i),a in c.items():
        d[x]+=a; d[step(x,i,1,n)]-=a
    return {x:a for x,a in d.items() if a}

# Independent genuine cell-root spanning tree, arbitrary internal roots
# at cell centers, periodic fine side 2L. No crossing link chosen as trunk.
def forest(L,n):
    trunks=set()
    for c in product(range(n//L),repeat=4):
        lo=tuple(L*z for z in c); root=tuple(u+L//2 for u in lo)
        allowed={tuple(u+v for u,v in zip(lo,off))
                 for off in product(range(L),repeat=4)}
        seen={root}; queue=deque([root])
        while queue:
            x=queue.popleft(); dirs=list(product(range(4),[-1,1])); R.shuffle(dirs)
            for i,sgn in dirs:
                y=step(x,i,sgn,n)
                if y in allowed and y not in seen:
                    seen.add(y); queue.append(y)
                    trunks.add((x if sgn>0 else y,i))
        assert seen==allowed
    assert len(trunks)==n**4-(n//L)**4
    return trunks

L=3; n=2*L
trunks=[forest(L,n) for _ in range(6)]
cnt=0; unique=0; trees=0; interior_trunk_witness=0
for x in product(range(n),repeat=4):
    C={(i,j):clover(x,i,j,n) for i,j in pairs}
    for i,j in combinations([1,2,3],2):
        e=(step(x,j,1,n),i)
        assert C[i,j][e]==-1 and all(e not in C[p] for p in pairs if p!=(i,j))
        unique+=1
    spatial=[C[2,3],{e:-a for e,a in C[1,3].items()},C[1,2]]
    temporal=[C[0,i] for i in [1,2,3]]
    for sg in [-1,1]:
        for c in [plus(a,b,sg) for a,b in zip(spatial,temporal)]:
            assert c and divergence(c,n)=={}
            cnt+=1
            for T in trunks:
                free={e:a for e,a in c.items() if e not in T}
                assert free and min(abs(a) for a in free.values())>=1
                trees+=1
                # The distinguished displaced edge can itself be a trunk;
                # another free coefficient is then still genuinely present.
                e=(step(x,2,1,n),1)
                if e in T: interior_trunk_witness+=1
print('actual unique displaced edges/all-site gradient-zero forms/free forest restrictions/trunk witness:',unique,cnt,trees,interior_trunk_witness)

# Exact scalar projector and offsite-column localization arithmetic.
for _ in range(400):
    t=F(R.randrange(-100,101),R.randrange(1,50))
    assert max(abs(t),abs(t-1))>=F(1,2)
    M=F(R.randrange(1,20)); h=F(R.randrange(1,12),8)
    e=h/(M*(M+h))
    assert h*(1/M-e)==M*e
    nblock=R.randrange(1,15)
    vals=[F(R.randrange(0,30),R.randrange(1,18)) for j in range(nblock)]
    total=sum(vals)
    if total>0: assert max(vals)>=total/nblock
print('projector and column arithmetic:',400)

# Signed original exterior polynomials, monomials are bitsets.
def add(a,b):
    c=dict(a)
    for I,v in b.items():
        c[I]=c.get(I,0)+v
        if not c[I]: del c[I]
    return c
def scale(a,s):
    return {I:v*s for I,v in a.items() if v*s}
def sign(I,J):
    return (-1)**sum((J & ((1<<i)-1)).bit_count() for i in range(I.bit_length()) if I>>i&1)
def mul(a,b):
    c={}
    for I,v in a.items():
        for J,w in b.items():
            if I&J: continue
            c=add(c,{I|J:sign(I,J)*v*w})
    return c
def mm(A,B):
    n=len(A); C=[[{} for j in range(n)] for i in range(n)]
    for i,j,k in product(range(n),repeat=3):
        C[i][j]=add(C[i][j],mul(A[i][k],B[k][j]))
    return C
def ma(A,B): return [[add(a,b) for a,b in zip(x,y)] for x,y in zip(A,B)]
def ms(A,s): return [[scale(a,s) for a in row] for row in A]
def ident(n): return [[{0:F(1)} if i==j else {} for j in range(n)] for i in range(n)]
def zeros(n): return [[{} for j in range(n)] for i in range(n)]
def tr(A):
    s={}
    for i in range(len(A)): s=add(s,A[i][i])
    return s
def qrow(K):
    n=len(K)
    return max(max(sum(abs(a) for j in range(n) for a in K[i][j].values()) for i in range(n)),
               max(sum(abs(a) for j in range(n) for a in K[j][i].values()) for i in range(n)))
def pauli(K,m):
    n=len(K); row=[F(0)]*n; col=[F(0)]*n
    out=zeros(n); kept=0
    def go(x0,x,I,w,v,j):
        nonlocal kept
        if j==m:
            row[x0]+=w; col[x]+=w
            out[x0][x]=add(out[x0][x],{I:v})
            kept+=1
            return
        for y in range(n):
            for J,a in K[x][y].items():
                if I&J: continue
                go(x0,y,I|J,w*abs(a),v*a*sign(I,J),j+1)
    for x in range(n): go(x,x,0,F(1),F(1),0)
    return max(max(row),max(col)),out,kept

# Genuine original labels local to each column; nonzero bidirectional
# same-site-pair weights and additional mixed labels.
cases=0; paths=0; finite_inv=0; tail_cases=0
for _ in range(120):
    n=5; K=zeros(n); c=F(1,10)
    for x in range(n):
        for y in [(x-1)%n,(x+1)%n]:
            I=3<<(2*y)
            K[x][y][I]=F(R.choice([-1,1])*R.randrange(1,8),10)
            J=(1<<(2*y))|(1<<(2*x+1))
            K[x][y]=add(K[x][y],{J:F(R.randrange(-1,2),20)})
    q=qrow(K); powers=[ident(n)]
    for m in range(1,7): powers.append(mm(powers[-1],K))
    assert powers[6]==zeros(n)
    for m in range(1,5):
        a,B,num=pauli(K,m); paths+=num
        assert B==powers[m] and qrow(B)<=a<=q**m
        if m==4: assert a<=q**4-c**4
        cases+=1
    # Actual finite full inverse and trace log vs reblocked residues.
    S=zeros(n); log={}
    for r in range(6): S=ma(S,ms(powers[r],(-1)**r))
    assert mm(ma(ident(n),K),S)==ident(n)
    assert mm(S,ma(ident(n),K))==ident(n)
    for r in range(1,6): log=add(log,scale(tr(powers[r]),F((-1)**(r+1),r)))
    for m in [2,3,4]:
        E=zeros(n); V=zeros(n)
        for r in range(m): E=ma(E,ms(powers[r],(-1)**r))
        for j in range(0,6,m): V=ma(V,ms(powers[j],(-1)**j))
        assert mm(E,V)==S
        log2={}
        for j in range(0,6,m):
            for r in range(m):
                k=j+r
                if 1<=k<6:
                    log2=add(log2,scale(tr(mm(powers[j],powers[r])),F((-1)**(k+1),k)))
        assert log2==log
        finite_inv+=1
    # Delete small coefficient rows: exact compatible-path test error
    # bounded by m-row telescoping even after filtering.
    Ls=[[{I:v for I,v in a.items() if abs(v)>F(1,20)} for a in row] for row in K]
    Delta=ma(K,ms(Ls,-1)); err=qrow(Delta); C=max(q,qrow(Ls))
    for m in [2,3,4]:
        a,_,_=pauli(K,m); b,_,_=pauli(Ls,m)
        assert abs(a-b)<=m*C**(m-1)*err
        tail_cases+=1
print('Pauli compatible finite matrix powers / kept exact paths:',cases,paths)
print('finite block inverse and exact grouped Pf trace-log polynomial:',finite_inv)
print('finite compatible-path tail telescoping:',tail_cases)

# Actual strict improvement in same block norm, exact simple positive
# local-pair cycle fixture (not a numerical physical lattice).
for _ in range(200):
    n=R.randrange(3,9); K=zeros(n)
    for x in range(n):
        for y in [(x-1)%n,(x+1)%n]: K[x][y][3<<(2*y)]=F(1,2)
    assert qrow(K)==1
    c=F(1,2); a,_,_=pauli(K,4)
    assert a<=1-c**4<1
    q=F(1001,1000)
    assert q**4-c**4<1
    a2,_,_=pauli(ms(K,q),4)
    assert a2<1 and qrow(ms(K,q))>1
print('strict enlargement finite fixtures:',200)
