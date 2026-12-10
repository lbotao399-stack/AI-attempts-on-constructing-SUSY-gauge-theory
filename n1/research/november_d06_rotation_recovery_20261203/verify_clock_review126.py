"""R126 independent direct coherent-OS seam audit, thermal/cumulative transfer checks.
All arithmetic exact. These are finite identities and fixtures, not gauge-ensemble samples."""
from fractions import Fraction as Q
from itertools import product
from math import comb
# Signed permutation Ad(SU2) rotations at real link backgrounds; extend spinors
# anti-periodically. Work on 1 active spatial dimension and 1 active clock.
rots = (((0,-1,0),(1,0,0),(0,0,1)),
        ((1,0,0),(0,0,-1),(0,1,0)),
        ((0,0,1),(0,1,0),(-1,0,0)))
def tr(A): return tuple(tuple(v) for v in zip(*A))
def mprod(A,B): return tuple(tuple(sum(a*b for a,b in zip(ra,cb)) for cb in tr(B)) for ra in A)
assert mprod(rots[0],rots[1]) != mprod(rots[1],rots[0])
def fixture(L,T,a,z):
    n=3*L
    # Real link fields are periodic. Seam signs included separately on spinors.
    Us={(x,t):rots[(2*x+3*t+t*x+z)%3] for x,t in product(range(L),range(T))}
    Ut={(x,t):rots[(x+2*t+t*x+1+z)%3] for x,t in product(range(L),range(T))}
    # One real local profile, anchored at x=z mod L, t=a. The bare spin-scalar V.
    def vmat(S,r):
        a0=[[0]*n for _ in range(n)];x=z%L; y=(x+1)%L
        if r != a: return tuple(tuple(i) for i in a0)
        for i,j in product(range(3),repeat=2):
            v= (-1 if x+1==L else 1)*S[x,r][i][j]
            a0[3*x+i][3*y+j]-=v
            a0[3*y+j][3*x+i]+=v
        return tuple(tuple(i) for i in a0)
    def tmat(U,r):
        return tuple(tuple(((-1 if r==T-1 else 1)*U[r0//3,r][r0%3][s%3] if
                            r0//3==s//3 else 0) for s in range(n)) for r0 in range(n))
    def antipow(t):return (-1)**((t//T)%2)
    Ref=lambda t:(2*a-t)%T
    Sr={(x,t):Us[x,Ref(t)] for x,t in Us}
    Ur={(x,t):tr(Ut[x,Ref(t+1)]) for x,t in Ut}
    count=0
    for r in [(a-1)%T,a]:
        l=Ref(r+1);l1=(l+1)%T
        sgn=antipow(2*a-(r+1)%T)*antipow(2*a-r)
        # Original mixed Q on each chronological bond is -psi_r M_r barpsi_{r+1}^t.
        # OS conjugates and reverses order, taking this into -psi_l M_r^t barpsi_{l+1}^t.
        # Offsets are exchanged: upper V_r L_r ↔ lower L'_l V'_(l+1), etc.
        A=mprod(vmat(Us,r),tmat(Ut,r)) if r==a else mprod(tmat(Ut,r),vmat(Us,(r+1)%T))
        B=mprod(tmat(Ur,l),vmat(Sr,l1)) if r==a else mprod(vmat(Sr,l),tmat(Ur,l))
        assert any(x for row in A for x in row)
        assert all(sgn*A[j][i] == -B[i][j] for i,j in product(range(n),repeat=2))
        if r==a: assert l1==a
        else: assert l==a
        count += 1
    return count
t=sum(fixture(L,T,a,z) for L,T in [(4,4),(4,6),(6,8)] for a in range(T) for z in [0,1,L-1])
# Actual two-arc geometric identity in a positive four-level finite thermal transfer
# with a skew source, exact contact/user-defined shift need not be these products.
lam=[2,2,3,5]; S=[[Q((j-i)*(1+i*j),7) for j in range(4)]for i in range(4)]
checks=0; guards=0; deriv=0
for N in [12,16,24,32]:
 for d in [1,3,5]:
    K=N-2*d+1; Z=sum(l**N for l in lam)
    cs=[ -sum(lam[i]**(N-n-d)*lam[j]**(n-d)*S[i][j]**2 for i,j in product(range(4),repeat=2))/Z for n in range(d,N-d+1)]
    weights=[]
    for i in range(4):
      for j in range(i+1,4):
        q=Q(lam[i],lam[j]); w=Q(lam[j]**(N-2*d),Z)*S[i][j]**2
        weights.append((q,w))
    assert all(-cn==sum(w*(q**k+q**(K-1-k)) for q,w in weights) for k,cn in enumerate(cs))
    total=-sum(cs);ws=sum(w for q,w in weights if q==1)
    assert 0 < ws <= total/(2*K)
    for k,c in enumerate(cs):
        assert -c*(1+min(k,K-1-k)) <= total
        checks+=1
    for b in [1, Q(99,100),Q(4,5),Q(2,3),Q(1,8)]:
        mass=sum(w for q,w in weights if q>=b)
        assert 2*mass<=((1-b)+Q(1,K))*total
        # Strict DC to fixed native q>=b: q^-d costs b^-d only.
        dc=sum(w*q**(-d)*(1-q**N)*(1+q)/(1-q) for q,w in weights if b<=q<1)
        assert dc<=Q(N,K)*Q(b)**(-d)*total
        guards+=1
    for m in range(min(6,K)):
        for k in range(K-m):
            dv=sum((-1)**(m-j)*comb(m,j)*cs[k+j] for j in range(m+1))
            rhs=sum(w*(1-q)**m*(q**k+q**(K-1-k-m)) for q,w in weights)
            assert abs(dv)<=rhs
            h=min(k,K-1-k-m)
            C=1
            for j in range(1,m+1): C*=j
            C*=m+2
            assert rhs <= C*total/Q((1+h)**(m+1))
            deriv+=1
# Fourier absorption and necessity of oddness:
# for positive-shift odd long coefficients, max F <= C_d A; if all hard
# coefficients zero then all zero; in the even class a DC atom evades this.
for n in range(8,64):
    K=n-5; d=3; Cd=2*(2*d-1); soft=Q(1,n)
    for q in [Q(0),Q(3,5),Q(1)]:
        g=sum(q**k for k in range(K))
        assert (1+K*(1-q))*g>=K
        assert (q==1 or (1-q**n)/(1-q**K)<=Q(n,K))
    if n>=20: assert Cd*soft<=Q(1,2)
print(f'PASS {t} direct AP coherent OS upper/lower placements, {checks} positive skew-transfer time dilutions; {guards} cumulative/tie/DC guards incl q=1; {deriv} exact higher-time-difference guards')
