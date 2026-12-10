#!/usr/bin/env python3
"""Finite exact checks for R117 ordered source/CP maps; not a uniform Wilson proof."""
import itertools as it
import random
import sympy as s

R=s.Rational; I=s.I
rng=random.Random(117)

def fixture(n):
    dim=1<<n; Z=s.zeros(dim); Id=s.eye(dim)
    c=[]
    for i in range(n):
        c.append(s.SparseMatrix(dim,dim,{(m^(1<<i),m):(-1)**((m&((1<<i)-1)).bit_count()) for m in range(dim) if m>>i&1}))
    cd=[a.H for a in c]
    parity=s.diag(*[(-1)**m.bit_count() for m in range(dim)])
    return c,cd,Z,Id,parity

def equal(a,b): return all(s.expand(x)==0 for x in (a-b))

def gamma(M):
    n=M.rows; dim=1<<n; out=s.zeros(dim)
    lists=[[i for i in range(n) if a>>i&1] for a in range(dim)]
    for a,b in it.product(range(dim),repeat=2):
        aa,bb=lists[a],lists[b]
        if len(aa)==len(bb): out[a,b]=M.extract(aa,bb).det() if aa else 1
    return out

def gauss(B,A,r,c,Z,Id):
    n=B.rows; pair=-sum((A[i,j]*c[i]*c[j] for i,j in it.product(range(n),repeat=2)),Z)/(2*r)
    L=Id; V=Id
    for i in range(1,n//2+1): V=V*pair/i; L=L+V
    return L*gamma(r*B.inv())*L.H*B.det(), L

def literal(terms,C,r,c,cd,Z):
    out=Z.copy()
    for a,w in terms:
        if not a or len(set(w))<len(w): continue
        p=[i for t,i in w if t=='p']; b=[i for t,i in w if t=='b']
        sign=(-1)**sum(t=='b' and u=='p' for k,(t,i) in enumerate(w) for u,j in w[k+1:])
        M=C
        for i in reversed(p): M=c[i]*M
        for j in b: M=M*cd[j]
        out+=a*sign*r**(-R(len(w),2))*M
    return out

def graded_word(w,C,r,c,cd):
    M=C; parity=0
    for t,i in reversed(w):
        M=(c[i]*M if t=='p' else (-1)**parity*M*cd[i])/s.sqrt(r)
        parity^=1
    return M

def mark(k,B,A,r):
    n=B.rows; h=s.zeros(n); h[k,k]=1
    mixed=h-(B*h*B-A.H*h*A)/r**2
    pair=-(B*h*A+A*h*B)/r**2
    barpair=-(A.H*h*B+B*h*A.H)/r**2
    terms=[(B[k,k]/r,())]
    for i,j in it.product(range(n),repeat=2):
        if mixed[i,j]: terms.append((-r*mixed[i,j],(('b',i),('p',j))))
        if pair[i,j]: terms.append((-r*pair[i,j]/2,(('p',i),('p',j))))
        if barpair[i,j]: terms.append((-r*barpair[i,j]/2,(('b',i),('b',j))))
    return terms

def product(a,b): return [(z*w,p+q) for z,p in a for w,q in b]

def cp(k,M,c,cd): return c[k]*M*cd[k]+cd[k]*M*c[k]

# Ordered exterior map: all words up to length four in two modes, repeated labels included.
c,cd,Z,Id,parity=fixture(2); r=R(1,4); C=s.diag(2,3,5,7)
count_graded=0
for a in range(5):
    for w in it.product(tuple(it.product(('p','b'),range(2))),repeat=a):
        assert equal(graded_word(w,C,r,c,cd),literal([(1,w)],C,r,c,cd,Z)),w
        count_graded+=1

# Actual Gaussian: disjoint enlarged canonical supports {0,1} and {2,3};
# B and A connect 1 to 2 so the inverse Gaussian is NOT a site factorization.
n=4; c,cd,Z,Id,_=fixture(n)
count_single=count_multi=count_overlap=count_conj=count_joint=0
for rep in range(2):
    B=s.diag(1,1,1,1); A=s.zeros(n)
    for i in range(n-1):
        B[i,i+1]=B[i+1,i]=R(rep+i+2,23)
        A[i,i+1]=R(i+1,31)+I*R(rep+1,29); A[i+1,i]=-A[i,i+1]
    C,L=gauss(B,A,r,c,Z,Id)
    cps=[cp(k,C,c,cd) for k in range(n)]
    marks=[mark(k,B,A,r) for k in range(n)]
    for k in range(n):
        assert equal(literal(marks[k],C,r,c,cd,Z),cps[k]); count_single+=1
    for a,b in [(0,3),(3,0)]:
        result=literal(product(marks[a],marks[b]),C,r,c,cd,Z)
        assert equal(result,cp(a,cps[b],c,cd))
        assert equal(result,cp(b,cps[a],c,cd)); count_multi+=2
    # Overlap is deliberately not claimed to equal the independently dressed product.
    for a,b in [(0,0),(1,2),(2,1),(1,1)]:
        result=literal(product(marks[a],marks[b]),C,r,c,cd,Z)
        if not equal(result,cp(a,cps[b],c,cd)): count_overlap+=1
    # Check raw one-sided Φ(C) C^-1 identity without using inverse electric operator.
    Bi=B.inv()
    lhs_cd=[sum((r*Bi[k,j]*cd[j]+(Bi*A)[k,j]*c[j] for j in range(n)),Z) for k in range(n)]
    lhs_c =[sum(((B/r+A.H*Bi*A/r)[k,j]*c[j]+(A.H*Bi)[k,j]*cd[j] for j in range(n)),Z) for k in range(n)]
    for k in range(n):
        assert equal(C*cd[k],lhs_cd[k]*C); count_conj+=1
        assert equal(C*c[k],lhs_c[k]*C); count_conj+=1
        assert equal(cps[k],(c[k]*lhs_cd[k]+cd[k]*lhs_c[k])*C); count_conj+=1
    # Relative CAR with an invertible exact Cholesky surrogate J from independently
    # chosen rational Q and L. It need not be the same C; check full algebra and metric.
    Q=s.eye(n)
    for i in range(n-1): Q[i,i+1]=Q[i+1,i]=R(i+2,20)
    J=L*gamma(Q); Ji=J.inv(); T=J.H*J
    U=[(Ji*c[k]*J, Ji*cd[k]*J) for k in range(n)]
    for x,y in [(0,3),(3,0),(0,1),(1,0)]:
        Hx=sum((u*u.H for u in U[x]),Z); Hy=sum((v*v.H for v in U[y]),Z)
        joint=Z.copy(); defect=Z.copy()
        for u,v in it.product(U[x],U[y]):
            G=u.H*v+v*u.H
            assert equal(G,G[0,0]*Id)
            assert equal(u*v+v*u,Z)
            assert equal(u.H*v.H+v.H*u.H,Z)
            joint+=u*v*v.H*u.H; defect+=u*G*v.H; count_joint+=3
        assert equal(Hx*Hy,joint+defect); count_joint+=1
    for k in range(n):
        for g in (c[k]+cd[k],I*(c[k]-cd[k])):
            a=Ji*g*J
            assert equal(a*a,Id)
            assert equal(T*a,a.H*T)
            assert equal(a.H*T*a,T); count_joint+=3
assert count_overlap>0

# Higher roster: all sites disjoint in this diagonal Gaussian, every ordered permutation.
c,cd,Z,Id,_=fixture(3); B=s.diag(R(4,5),R(7,8),R(9,10)); A=s.zeros(3)
C,_=gauss(B,A,r,c,Z,Id); marks=[mark(i,B,A,r) for i in range(3)]
count_triple=0
for perm in it.permutations(range(3)):
    assert equal(literal(product(product(marks[perm[0]],marks[perm[1]]),marks[perm[2]]),C,r,c,cd,Z),cp(perm[0],cp(perm[1],cp(perm[2],C,c,cd),c,cd),c,cd)); count_triple+=1

# Exact algebraic comparator: verify hard pair and normalized physical measure.
# Use f=sum of local marks (unnormalized) and divide squared pair by M, avoiding radicals.
count_cmp=0
for M in range(1,13):
    for N in (2*((max(M,2)+1)//2), 2*((max(M,2)+1)//2)+2):
        if N<2: continue
        K=s.Matrix([[2,1],[1,2]]); F=s.diag(4*M,M)
        eig=s.Matrix([[1,1],[1,-1]])/s.sqrt(2)
        assert equal(eig.T*K*eig,s.diag(3,1))
        assert (eig.T*F*eig)[0,1]**2/M==R(9,4)*M
        Z=3**N+1+(2**M-2)*R(1,4)**N
        p=3**N/Z; q=R(1,3)
        hard=(1-q**N)*(1-q*q)/(1+q)**2
        arc=sum((-1)**t*(q**t+q**(N-t)) for t in range(N))
        assert hard==arc
        assert R(9,4)*M*p*hard>=M*R(1,4)
        D=(1-q)*(1-q**(N-1)); assert R(9,4)*M*p*D>=M*R(1,4)
        count_cmp+=5
print(f"graded literal words: {count_graded}; complete single Gaussian flip: {count_single}")
print(f"disjoint joint Gaussian CP: {count_multi}; overlap witnesses: {count_overlap}; disjoint triples: {count_triple}")
print(f"raw one-leg C-conjugation: {count_conj}; relative CAR/contact/metric: {count_joint}")
print(f"algebraic comparator exact hard/Dirichlet and normalization: {count_cmp}")
