"""Exact rational controls for uniform geometric-good gate transfer.

Finite forest congruence, grouped color endpoint covariance, actual finite
site-ideal perturbation arithmetic, and conditional regression. No physical
lattice simulation; matrix geometry/source receipts remain the written proof.
"""
from fractions import Fraction as F
from itertools import product

def trans(A):return list(map(list,zip(*A)))
def mm(A,B):return [[sum((a*b for a,b in zip(r,c)),F(0)) for c in zip(*B)] for r in A]
def ma(A,B):return [[a+b for a,b in zip(r,s)] for r,s in zip(A,B)]
def ms(A,s):return [[s*a for a in r] for r in A]
def eye(n):return [[F(i==j) for j in range(n)] for i in range(n)]
def inv(A):
    n=len(A)
    a=[r.copy()+e for r,e in zip(A,eye(n))]
    for i in range(n):
        k=next(k for k in range(i,n) if a[k][i]);a[k],a[i]=a[i],a[k]
        v=a[i][i];a[i]=[x/v for x in a[i]]
        for j in range(n):
            if j!=i:
                v=a[j][i];a[j]=[x-v*y for x,y in zip(a[j],a[i])]
    return [r[n:] for r in a]
def norm(A):return max(max((sum(abs(x) for x in r) for r in A),default=0),
                        max((sum(abs(x) for x in r) for r in trans(A)),default=0))
def block(A,I,J):return [[A[i][j] for j in J] for i in I]

forest=0
for n in (2,3,4,5):
    for salt in range(24):
        R=[[F((i+3*j+salt)%9-4,7) for j in range(n)] for i in range(n)]
        KH=ma(mm(trans(R),R),eye(n))
        J=[[F(1 if i==j else ((i+j+salt)%5-2 if j>i else 0),3 if i!=j else 1)
             for j in range(n)] for i in range(n)]
        LH=[[F((i+2*j+salt)%7-3,5) for j in range(n)] for i in range(n+1)]
        LF=mm(LH,J)
        KF=mm(mm(trans(J),KH),J)
        assert mm(mm(LF,inv(KF)),trans(LF))==mm(mm(LH,inv(KH)),trans(LH))
        forest+=1

def rot(a,b):
    M=eye(3)
    M[a][a]=M[b][b]=F(3,5); M[a][b]=-F(4,5); M[b][a]=F(4,5)
    return M
rots=[eye(3),rot(0,1),rot(0,2),rot(1,2)]
color=0
for s,t,k in product(range(4),range(4),range(-3,4)):
    O,P=rots[s],rots[t]
    A=[[F((i+2*j+k)%7-3,5) for j in range(3)] for i in range(3)]
    B=mm(mm(O,A),trans(P))
    # A^T A and B^T B are exactly orthogonally similar: singular values
    # unchanged, including all nonnormal 3x3 endpoint blocks.
    assert mm(trans(B),B)==mm(mm(P,mm(trans(A),A)),trans(P))
    C=ms(eye(3),F(k,7))
    assert mm(trans(C),C)==ms(eye(3),F(k*k,49))
    color+=1

# Signed exterior algebra for a true finite local ideal at each site.
ONE={0:F(1)}
def add(*xs):
    z={}
    for x in xs:
        for k,v in x.items():
            z[k]=z.get(k,F(0))+v
            if not z[k]:del z[k]
    return z
def sc(x,s):return {k:v*s for k,v in x.items() if v*s}
def sign(a,b):
    return (-1)**sum((b&((1<<i)-1)).bit_count() for i in range(a.bit_length()) if a>>i&1)
def mul(x,y):
    return add(*[{a|b:u*v*sign(a,b)} for a,u in x.items() for b,v in y.items() if not a&b])
def e_mm(A,B):return [[add(*(mul(a,b) for a,b in zip(r,c))) for c in zip(*B)] for r in A]
def e_ma(A,B):return [[add(a,b) for a,b in zip(r,s)] for r,s in zip(A,B)]
def e_ms(A,s):return [[sc(a,s) for a in r] for r in A]
def e_eye(n):return [[ONE if i==j else {} for j in range(n)] for i in range(n)]
def e_norm(A):
    # true complete coefficient l1 row/column at unit weights.
    return norm([[sum(abs(v) for v in x.values()) for x in r] for r in A])
def diag(A):return [[a if i//2==j//2 else {} for j,a in enumerate(r)] for i,r in enumerate(A)]
def off(A):return e_ma(A,e_ms(diag(A),-1))
def binv(A):
    d=diag(A)
    d2=e_mm(d,d)
    assert not any(x for r in e_mm(d2,d) for x in r)
    return e_ma(e_ma(e_eye(len(A)),e_ms(d,-1)),d2)

pert=0
for salt in range(120):
    n=6
    def P(scale,offset):
        M=[]
        for i in range(n):
            r=[]
            for j in range(n):
                k=(i+2*j+salt+offset)%n
                if k==j:k=(k+1)%n
                v=F((i+3*j+salt+offset)%5-2,scale)
                r.append(mul({1<<j:F(1)},{1<<k:v}))
            M.append(r)
        return M
    P0=P(60,1); Pw=e_ma(P0,P(500,2))
    delta=e_norm(e_ma(Pw,e_ms(P0,-1)))
    a=max(e_norm(diag(Pw)),e_norm(diag(P0)))
    ao=e_norm(off(P0)); B0=binv(P0); Bw=binv(Pw)
    assert e_norm(e_ma(Bw,e_ms(B0,-1))) <= delta*(1+2*a)
    Q0=e_mm(B0,off(P0)); Qw=e_mm(Bw,off(Pw))
    R=1+a+a*a
    assert e_norm(e_ma(Qw,e_ms(Q0,-1))) <= delta*(R+ao*(1+2*a))
    assert e_norm(Q0)<F(1,2) and e_norm(Qw)<F(3,4)
    pert+=1

def cond(C,R,T):
    U=block(C,R,R)
    if not T:return U
    return ma(U,ms(mm(mm(block(C,R,T),inv(block(C,T,T))),block(C,T,R)),-1))

reg=0
for salt in range(48):
    n=3
    A=[[F((i+2*j+salt)%7-3,5) for j in range(n)] for i in range(n)]
    C0=ma(mm(A,trans(A)),eye(n))
    # actual complete color fibers of each link and arbitrary orthogonal
    # rotations at its two endpoints.
    C=[[C0[i//3][j//3]*F(i%3==j%3) for j in range(3*n)] for i in range(3*n)]
    O=[[rots[(i//3+salt)%4][i%3][j%3] if i//3==j//3 else F(0)
        for j in range(3*n)] for i in range(3*n)]
    Cg=mm(mm(O,C),trans(O))
    for t in ([],[0,1,2],[3,4,5],[0,1,2,3,4,5]):
        r=[i for i in range(3*n) if i not in t]
        Or=block(O,r,r)
        assert cond(Cg,r,t)==mm(mm(Or,cond(C,r,t)),trans(Or))
        reg+=1
C=[[F(1),F(2)],[F(2),F(5)]]
v=[F(5),F(-2)]
B=[[a*b/10 for b in v] for a in v]
CR=[[F(0),F(0)],[F(0),cond(C,[1],[0])[0][0]]]
assert norm(mm(C,B))==F(7,10)
assert norm(mm(CR,B))==F(14,10)
print("PASS exact forest congruence",forest,"grouped color blocks",color,"finite site perturbation",pert,"conditional gauge",reg,"monotonicity counterexample",1)
