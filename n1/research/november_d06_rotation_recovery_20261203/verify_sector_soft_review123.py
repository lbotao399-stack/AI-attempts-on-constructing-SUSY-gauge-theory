"""Independent exact positive transfer with 8 electric characters; a genuine edge mark and its contacts.
Illustrates why only the trivial projected sector's winding part is a clock-diagonal innovation.
"""
from fractions import Fraction as F
from functools import reduce
G=range(8)
def ch(e,g):return (-1)**((e&g).bit_count()%2)
def add(A,B):return tuple(a+b for a,b in zip(A,B))
def scale(c,A):return tuple(c*a for a in A)
def mm(A,B):
  a,b,c,d=A;e,f,g,h=B
  return (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)
def tr(A):return A[0]+A[3]
I=(1,0,0,1)
def pw(A,n):
    out=I
    while n:
        if n&1:out=mm(out,A)
        A=mm(A,A);n//=2
    return out
def acc(mats):return reduce(add,mats,(0,0,0,0))
def point(f,A,B):return tuple(f(a,b) for a,b in zip(A,B))
# T_{a,g;b,h}=K_{ab}(g+h); each character is a 2 by 2 symmetric positive definite block.
count=0
for seed in range(1,6):
    B=16
    K=[(7+(seed*2*g)%13,1+(seed+g)%3,1+(seed+g)%3,8+(g+seed)%11) for g in G]
    K[0]=add(K[0],(300,0,0,300))
    f=[(g+seed-4,2*g-seed,2*g-seed,2-g*seed) for g in G]
    def spec(R,e):return acc(scale(ch(e,g),R[g]) for g in G)
    Kf=[point(lambda x,y:x*y,k,m) for k,m in zip(K,f)]
    Kff=[point(lambda x,y:x*y*y,k,m) for k,m in zip(K,f)]
    A=[spec(K,e) for e in G]; D=[spec(Kf,e) for e in G]; DD=[spec(Kff,e) for e in G]
    assert all(M[0]>0 and M[0]*M[3]>M[1]*M[2] for M in A)
    Z=[tr(pw(M,B)) for M in A]
    Zeta=[sum(ch(e,eta)*z for e,z in enumerate(Z)) for eta in G]
    assert all(z>0 for z in Zeta)
    assert 8*Z[0]==sum(Zeta) and 8*Z[0]>=sum(Z)
    def pair(e,j):
        if j==0:return tr(mm(DD[e],pw(A[e],B-1)))
        return tr(mm(mm(mm(D[e],pw(A[e],j-1)),D[e]),pw(A[e],B-1-j)))
    # Adjoint-observed mark when eta is sampled from the positive twist mixture, not fixed zero.
    J=point(lambda z,q:F(q,z),A[0],D[0])
    JD=point(lambda z,f:z*f,A[0],J)
    JDD=point(lambda z,f:z*f*f,A[0],J)
    assert JD==D[0]
    residue=[]
    for l in range(B):
        ad=tr(mm(JDD,pw(A[0],B-1))) if l==0 else tr(mm(mm(mm(JD,pw(A[0],l-1)),JD),pw(A[0],B-1-l)))
        tw=[sum(ch(e,t)*pair(e,l) for e in G) for t in G]
        assert sum(tw)==8*pair(0,l)
        # Full untwisted moment is convex sum of actual sector thermal moments.
        assert F(tw[0],Zeta[0])==sum(F(Z[e],sum(Z))*F(pair(e,l),Z[e]) for e in G)
        residue.append(F(pair(0,l)-ad,Z[0]));count+=1
    assert residue[0]>0 and not any(residue[1:])
    # Native signed comparison should not assert all sectors equal or a bound by sector zero alone.
    assert len({F(pair(e,2),Z[e]) for e in G})>1
print(f'PASS: {count} exact cutoff sector/lag and contact checks on five eight-character positive transfers; full thermal decomposition holds, unclosed mixture diagonal difference positive at lag zero only.')
