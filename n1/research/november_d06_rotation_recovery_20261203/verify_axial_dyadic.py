"""Finite exact checks, not a Wilson covariance estimate or construction."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product, combinations_with_replacement, permutations
from math import prod

counts = Counter()
def ck(s, p):
    if not p: raise AssertionError(s)
    counts[s] += 1

# Real rational diagonal positive-semidefinite transfer and non-symmetric marks.
for N,L in ((5,1),(8,2),(12,3)):
    for lam in ((0,1,2),(3,3,0),(2,0,0),(1,2,3)):
        lam = tuple(map(Q,lam)); Z=sum(v**N for v in lam)
        raw=[[Q((3*i+2*j+1)%7-3,3) for j in range(3)] for i in range(3)]
        mu=sum(v**(N-L)*raw[i][i] for i,v in enumerate(lam))/Z
        A=[[raw[i][j]-(mu*lam[i]**L if i==j else 0) for j in range(3)] for i in range(3)]
        ck('centering',sum(v**(N-L)*A[i][i] for i,v in enumerate(lam))==0)
        atoms = [(x>=y, min(x,y)/max(x,y), max(x,y)**(N-2*L)*A[i][j]**2/Z)
                 for i,x in enumerate(lam) for j,y in enumerate(lam) if max(x,y)]
        cs=[]
        for t in range(L,N-L+1):
            def moment(M):
                return sum(x**(N-L-t)*y**(t-L)*M[i][j]**2 for i,x in enumerate(lam)
                           for j,y in enumerate(lam))/Z
            v=moment(A); cs.append(v)
            ck('centering',v==moment(raw)-mu**2)
            ck('split',v==sum(w*r**(t-L if forward else N-L-t) for forward,r,w in atoms))
        J=N-2*L+1
        ck('endpoint',sum(w for _,_,w in atoms)<=cs[0]+cs[-1])
        ck('endpoint',sum(cs)==sum(w*sum(r**k for k in range(J)) for _,r,w in atoms))

# Q[zeta_N]=Q[X]/(X^(N/2)+1) for the specified powers of two.
def comb(n,terms):
    out=[Q(0)]*(n//2)
    for k,v in terms: out[k%(n//2)]+= (1 if k%n<n//2 else -1)*v
    return out
for N in (4,8,16):
    for L in range(1,N//2):
        J=N-2*L+1
        for u in map(Q,(0,Q(2,3),1)):
            for h in range(N):
                # Evaluate (1-u*z)G(z), cross-multiplied at u=z=1 too.
                terms=[(h*(L+j),u**j) for j in range(J)]
                ck('cyclotomic_fold',comb(N,terms+[(k+h,-u*v) for k,v in terms])
                   ==comb(N,[(h*L,1),(h*(1-L),-u**J)]))
                # Dephase exact numerator on the same periodic-root ring.
                K=2*L-1
                dephase=[(h*L,1-u**J)]
                for j in range(K):
                    dephase += [(h*(L-j),u**J),(h*(L-j-1),-u**J)]
                ck('dephase_numerator',comb(N,dephase)==comb(N,[(h*L,1),(h*(1-L),-u**J)]))

    for h in range(N):
        for L in range(1,N//2):
            d=min(h,N-h)
            for shift in range(-L,L+1):
                x=(h-shift)%N
                ck('phase_shift_periodic_dist',max(0,d-L)<=min(x,N-x))
    seq=[Q((k*k+2*k+1)%7,3) for k in range(N)]
    for h in range(N):
        diff=seq; rhs=comb(N,[(h*k,v) for k,v in enumerate(seq)])
        for r in range(1,9):
            diff=[diff[(k+1)%N]-x for k,x in enumerate(diff)]
            rhs=comb(N,[(k-h,v) for k,v in enumerate(rhs)]+[(k,-v) for k,v in enumerate(rhs)])
            ck('periodic_difference',comb(N,[(h*k,v) for k,v in enumerate(diff)])==rhs)
for x in product((0,Q(1,8),Q(1,2),3,16),repeat=4):
    ck('max8',prod((1+v)**2 for v in x)<=(1+max(x))**8)
for d in (0,1,2,3,8,16,255):
    for p in range(1,10):
        ck('dyadic_sum',sum(v/(1+d*v)**2 for v in (Q(1,2**j) for j in range(p)))<=8*Q(1,1+d))

# Direct spin sum over 2^N states, no transfer-matrix formula used for 'actual'.
for N in (3,4,6):
    for u in (Q(0),Q(1,3),Q(2,3),Q(9,10)):
        states=[(s,prod(1+u*x*s[(i+1)%N] for i,x in enumerate(s))) for s in product((-1,1),repeat=N)]
        Z=sum(w for _,w in states)
        @lru_cache(None)
        def actual(par):
            return sum(w*prod(s[i] for i in par) for s,w in states)/Z
        def C(i,j):
            d=(j-i)%N; return (u**d+u**(N-d))/(1+u**N)
        @lru_cache(None)
        def wick(xs):
            if not xs: return 1
            return sum(C(xs[0],xs[j])*wick(xs[1:j]+xs[j+1:]) for j in range(1,len(xs)))
        for n in range(7):
            for xs in combinations_with_replacement(range(N),n):
                par=tuple(i for i in range(N) if xs.count(i)%2)
                s=actual(par)
                if n%2: ck('Ising_odd',s==0); continue
                ell=sum(xs[j+1]-xs[j] for j in range(0,n,2))
                ck('Ising_even',s==(u**ell+u**(N-ell))/(1+u**N))
                ck('Wick_domination',0<=s<=wick(xs))
        for i in range(N):
            r=sum(C(i,j) for j in range(N))
            ck('row_mass',r*(1-u)/(1+u)==(1-u**N)/(1+u**N)<=1)
        actual.cache_clear(); wick.cache_clear()

# Normalized Sylvester matrix is a proper rotation, not merely orthogonal.
H=[[Q((-1)**((i&j).bit_count()),2) for j in range(4)] for i in range(4)]
det=sum((-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))
        *prod(H[i][p[i]] for i in range(4)) for p in permutations(range(4)))
ck('proper_rotation',det==1)
for i,j in product(range(4),repeat=2):
    ck('proper_rotation',sum(H[i][k]*H[j][k] for k in range(4))==(i==j))
def harmonic(x): return sum(a**4 for a in x)-sum(a*a for a in x)**2/2
for i,sgn in product(range(4),(-1,1)):
    v=[Q(sgn*(j==i)) for j in range(4)]
    w=[sum(h*t for h,t in zip(row,v)) for row in H]
    ck('proper_rotation',harmonic(v)==Q(1,2) and harmonic(w)==-Q(1,4))
print('PASS',sum(counts.values()),'assertions;',len(counts),'named groups')
for k in sorted(counts): print(k,counts[k])
