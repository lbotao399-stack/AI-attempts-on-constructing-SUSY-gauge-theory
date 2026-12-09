#!/usr/bin/env python3
"""Exact finite fixtures: all wedge degrees; no physical transfer assumptions."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import prod

def eye(d):
    return [[int(i==j) for j in range(d)] for i in range(d)]
def zero(d):
    return [[0 for j in range(d)] for i in range(d)]
def mul(A,B):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
def tm(A):
    return list(map(list,zip(*A)))
def add(A,B):
    return [[x+y for x,y in zip(a,b)] for a,b in zip(A,B)]
def sub(A,B):
    return [[x-y for x,y in zip(a,b)] for a,b in zip(A,B)]
def chain(M,d):
    A=eye(d)
    for B in M: A=mul(A,B)
    return A
def sign(p):
    return (-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))
def partitions(n):
    if n==0:
        yield (); return
    for old in partitions(n-1):
        yield old+((n-1,),)
        for j in range(len(old)):
            yield old[:j]+(old[j]+(n-1,),)+old[j+1:]

def exterior_jet(H,q,d):
    """Compute mixed coefficient directly in determinants over squarefree
    variables. Each assignment selects one entry per column, exactly each
    parameter once. Nothing uses the set-partition identity."""
    idx=list(combinations(range(d),q)); n=len(H)
    res=zero(len(idx))
    if n>q: return res
    perms=[(p,sign(p)) for p in permutations(range(q))]
    injections=list(permutations(range(q),n))
    for i,rows in enumerate(idx):
        for j,cols in enumerate(idx):
            s=0
            for p,par in perms:
                for assign in injections:
                    a={col:k for k,col in enumerate(assign)}
                    s+=par*prod(
                        H[a[k]][rows[p[k]]][cols[k]] if k in a
                        else int(rows[p[k]]==cols[k]) for k in range(q))
            res[i][j]=s
    return res

def run_partitions():
    d=4
    H=[
      [[1,2,0,-1],[0,0,3,2],[2,-1,0,0],[2,3,1,1]],
      [[0,2,1,0],[-1,0,0,1],[3,0,1,1],[0,1,-2,0]],
      [[0,0,-1,1],[0,1,3,-2],[1,2,0,1],[1,0,3,2]],
      [[0,1,-1,0],[1,0,0,3],[2,1,0,-1],[1,0,0,2]]
    ]
    assert mul(H[0],H[1])!=mul(H[1],H[0])
    cases=0
    for n,bell in enumerate([1,1,2,5,15]):
        if n==0: continue
        P=list(partitions(n)); assert len(P)==len(set(P))==bell
        for q in range(d+1):
            J=exterior_jet(H[:n],q,d); k=len(J)
            M=[exterior_jet([h],q,d) for h in H[:n]]
            S=zero(k); T=zero(k)
            for pi in P:
                term=exterior_jet([chain([H[j] for j in B],d) for B in pi],q,d)
                S=add(S,term)
                if any(len(B)>1 for B in pi): T=add(T,term)
            assert S==chain(M,k)
            assert sub(S,T)==J
            if n==2:
                lhs=sub(mul(M[0],M[1]),mul(M[1],M[0]))
                rhs=exterior_jet([sub(mul(H[0],H[1]),mul(H[1],H[0]))],q,d)
                assert lhs==rhs
                # Same identity on a nontracial rational state, diagonal in
                # a chosen basis; this fixture does not claim a Gibbs law.
                ww=[Q(i+1,k*(k+1)//2) for i in range(k)]
                def ev(A): return sum(ww[i]*A[i][i] for i in range(k))
                ab=ev(mul(M[0],M[1])); ba=ev(mul(M[1],M[0]))
                k1=ev(exterior_jet([mul(H[0],H[1])],q,d))
                k2=ev(exterior_jet([mul(H[1],H[0])],q,d))
                ma,mb=map(ev,M)
                assert ev(J)-ma*mb==(ab+ba)/2-ma*mb-(k1+k2)/2
            cases+=1
    # Repeated parameters/sites: independent labels, same matrix.
    for n in range(1,5):
        for q in range(d+1):
            M=exterior_jet([H[0]],q,d)
            rhs=zero(len(M))
            for pi in partitions(n):
                rhs=add(rhs,exterior_jet([chain([H[0]]*len(B),d) for B in pi],q,d))
            assert chain([M]*n,len(M))==rhs
    return cases

def creator(u,q,d):
    """Degree-q -> degree-(q+1) operator, literal wedge signs."""
    idx=list(combinations(range(d),q)); out=list(combinations(range(d),q+1))
    A=[[0 for _ in idx] for _ in out]
    for j,J in enumerate(idx):
        for i,ui in enumerate(u):
            if i not in J:
                K=tuple(sorted((i,)+J))
                A[out.index(K)][j]=ui*(-1)**sum(x<i for x in J)
    return A

def rankone():
    d=4
    us=[(Q(3,5),Q(4,5),0,0),(0,Q(5,13),Q(12,13),0),(0,0,0,1),(0,1,0,0)]
    vs=[(0,1,0,0),(1,0,0,0),(0,Q(3,5),Q(4,5),0),(0,0,0,1)]
    H=[[[x*y for y in v] for x in u] for u,v in zip(us,vs)]
    for n in range(1,d+1):
        for q in range(d+1):
            J=exterior_jet(H[:n],q,d)
            if q<n:
                assert J==zero(len(J)); continue
            # Normal-ordered c†u1...c†un c(vn)...c(v1).
            X=eye(len(J))
            for j in range(n):
                X=mul(tm(creator(vs[j],q-j-1,d)),X)
            for j in reversed(range(n)):
                X=mul(creator(us[j],q-j-1,d),X)
            assert X==J
    # A repeated creation vector annihilates the entire mixed coefficient.
    for q in range(d+1):
        R=exterior_jet([H[0],H[0]],q,d)
        assert R==zero(len(R))

def locality():
    # Exact propagator locality fixture on an AP signed ring of circumference 8.
    d=8; shift=zero(d)
    for i in range(d): shift[(i+1)%d][i]=-1 if i==d-1 else 1
    T=add(shift,tm(shift))
    for i in range(d):
        for j in range(d): T[i][j]=Q(T[i][j],8)
    def distance(i,j): return min((i-j)%d,(j-i)%d)
    for l in range(d):
        A=chain([T]*l,d)
        assert all(A[i][j]==0 for i in range(d) for j in range(d) if distance(i,j)>l)
        assert max(sum(map(abs,row)) for row in A)<=Q(1,4)**l
    # Coefficients of any ordered block bound by exp(-c sum_edges) in
    # this fixture (replace exp(-c) by rational rho). Chain distance
    # suppression never vanishes if a nonsingleton separated block exists.
    rho=Q(1,4)
    for a in permutations(range(d),4):
        m=min(distance(i,j) for i,j in combinations(a,2))
        for pi in partitions(4):
            L=sum(distance(a[i],a[j]) for B in pi for i,j in zip(B,B[1:]))
            if len(pi)<4: assert L>=m and rho**L<=rho**m

def scalars():
    # True paired positive gap clock and the t-independent center, with r
    # a rational stand-in for e^-h. Even N fixture, exact square identity.
    for N in (4,10,36):
        for r in (Q(99,100),Q(4,5),Q(1,2)):
            for t in range(N):
                e=r**t+r**(N-t)-2*r**(N//2)
                assert e==r**min(t,N-t)*(1-r**abs(N//2-t))**2
                assert 0<=e<=(Q(N,2)*(1-r))**2
    for a in (Q(1,2),Q(1,10),Q(1,100)):
        P=Q(7); N=P/a; H=a**2/3; B=Q(2)
        assert (H+1/N)/N**3 <= (1+N*H)/N**4
        assert a**-6*(B/N**4)*(N*H)**2==B*H**2/(a**6*N**2)==B*H**2/(a**4*P**2)
        for d in range(5): assert a**-2*(a*d)**4==a**2*d**4

if __name__=='__main__':
    k=run_partitions(); rankone(); locality(); scalars()
    print(f"PASS: {k} noncommuting mixed jet/partition all-wedge cases plus repeated labels, rank-one normal-ordering signs, two-site commutator+connected Hessian, AP propagation/separated chains, centered thermal pair and physical exponents")
