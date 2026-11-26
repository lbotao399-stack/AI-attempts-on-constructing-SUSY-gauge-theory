from itertools import combinations
from math import comb

def pf(a, keep):
    if not keep:
        return 1
    i,*tail = keep
    return sum((-1)**k*a[i][j]*pf(a,tail[:k]+tail[k+1:]) for k,j in enumerate(tail))

def degree(a, pairs, den):
    n=len(pairs)
    actual=[sum(pf(a,list(ix))**2 for ix in combinations(range(2*n),2*(n-k))) for k in range(n+1)]
    coeff=[1]
    for s in pairs:
        nxt=[0]*(len(coeff)+1)
        for k,c in enumerate(coeff):
            nxt[k]+=s*s*c
            nxt[k+1]+=den*den*c
        coeff=nxt
    expected=[coeff[k]//den**(2*k) for k in range(n+1)]
    assert actual==expected, (actual,expected)
    return actual

# R contains three disjoint rational inter-pair orthogonal rotations, denominator 5.
# Work with 25*M so that every arithmetic operation is exact.
N=8; R=[[5*int(i==j) for j in range(N)] for i in range(N)]
for i,j in [(0,2),(1,5),(3,7)]:
    R[i][i]=R[j][j]=3; R[i][j]=-4; R[j][i]=4
assert all(sum(R[i][k]*R[j][k] for k in range(N))==25*int(i==j) for i in range(N) for j in range(N))
for s in [[1,2,3,5],[0,0,3,5],[0,0,0,5]]:
    a=[[sum(z*(R[i][2*t]*R[j][2*t+1]-R[i][2*t+1]*R[j][2*t]) for t,z in enumerate(s)) for j in range(N)] for i in range(N)]
    v=degree(a,[25*z for z in s],25)
    zeros=s.count(0)
    assert v[:zeros]==[0]*zeros and v[zeros]>0
    r=2; n=len(s); b=max(s[:r]); Xi2=s[2]**2*s[3]**2
    for k in range(r+1):
        if min(s[r:]) == 0: continue
        # high-pair omissions must be charged to actual tail singular values
        m=min(s[r:]); # compare after clearing all denominators, s are physical values
        physical=v[k]//25**(2*(n-k))
        lhs=physical*m**(2*k)
        rhs=Xi2*sum(comb(r,k-j)*comb(n-r,j)*b**(2*(r-k+j))*m**(2*(k-j)) for j in range(k+1))
        assert lhs<=rhs
    print('degree squared sums verified; pairs',s,'first nonzero source degree',2*zeros)
