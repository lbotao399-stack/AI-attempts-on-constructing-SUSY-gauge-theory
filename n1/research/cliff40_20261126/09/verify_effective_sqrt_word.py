"""Exact entry-word controls, not physical trajectory admission."""
from fractions import Fraction as Q
from itertools import product
import sympy as sp

# label (row,col,sqrt bound, coefficient, actual primitive site set).
A=[(0,0,Q(1),Q(1),{0}), (1,1,Q(1),Q(1),{1}),
   (0,1,Q(1,4),Q(1,16),{0,1,2}), (1,0,Q(1,4),Q(-1,16),{0,1,2})]
D=[(0,0,Q(1,10),Q(1,100),{0,3}), (1,1,Q(1,10),Q(-1,100),{1,3}),
   (0,1,Q(1,10),Q(1,100),{0,1}), (1,0,Q(1,10),Q(-1,100),{0,1})]
def H(X):
    return max(sum((l[2] for l in X if l[k]==i),Q(0)) for k in (0,1) for i in range(2))
def B(X):
    return max(sum((l[2] for l in X if x in l[4]),Q(0)) for x in range(4))
def matrix(X):
    M=sp.zeros(2)
    for i,j,p,a,s in X:M[i,j]+=sp.Rational(a.numerator,a.denominator)
    return M
def words(seq,close=False):
    for w in product(*seq):
        if any(w[i][1]!=w[i+1][0] for i in range(len(w)-1)): continue
        if close and w[-1][1]!=w[0][0]:continue
        p=Q(1); a=Q(1); sup=set()
        for i,j,t,b,s in w:p*=t;a*=b;sup.update(s)
        yield (w[0][0],w[-1][1],p,a,sup)
ha,hd,ba,bd=H(A),H(D),B(A),B(D); q=ha*hd; assert q<1
am,dm=matrix(A),matrix(D); m0=am.inv(); m=m0+dm
checks=0
for n in range(4):
    W=list(words([A,D]*n+[A]))
    assert matrix(W)==(am*dm)**n*am
    assert H(W)<=ha*q**n
    assert B(W)<=(n+1)*ba*q**n+(n*bd*ha*ha*q**(n-1) if n else 0)
    partial=sum(((-am*dm)**k*am for k in range(n+1)),sp.zeros(2))
    assert m*partial==sp.eye(2)+m0*((-1)**n*(am*dm)**(n+1))*am
    if n:
        Wc=list(words([A,D]*n,True))
        assert sum((l[3] for l in Wc),Q(0))==Q(sp.trace((am*dm)**n))
        hit=max(sum((abs(l[3]) for l in Wc if x in l[4]),Q(0)) for x in range(4))
        assert hit<=n*(ba*ba*ha**(2*n-2)*hd**(2*n)+bd*bd*ha**(2*n)*hd**(2*n-2))
    checks+=1
# Rank-two antisym: correct half and signed-permutation endpoint.
a=sp.Rational(3,7); e=sp.Matrix([[0,a],[0,0]])
s=(e-e.T)/2
assert s[0,1]==a/2 and s.T==-s
assert s.T*s==(a*a/4)*sp.eye(2)
print(f"PASS: {checks} exact inverse/trace levels and rank-two anti-symmetry")
# Finite compact-subgroup control of the covariance-label repair.  This is
# an exact finite color permutation analogue, not full SU2 Haar integration.
from itertools import permutations
import sympy as sp
from sympy import Matrix
perms=list(permutations(range(3)))
Gs=[]
for perm in perms:
    P=sp.zeros(3)
    for i,j in enumerate(perm):P[j,i]=1
    if P.det()==1:Gs.append(P)
def orbit_avg(F,U):
    return sum((G.T*F(G*U*G.T)*G for G in Gs),sp.zeros(3))/len(Gs)
U=Matrix([[1,2,3],[4,5,6],[7,8,9]])
def entry(i,j):
    return lambda V: Matrix(3,3,lambda a,b: V[i,j] if (a,b)==(i,j) else 0)
parts=[orbit_avg(entry(i,j),U) for i in range(3) for j in range(3)]
assert sum(parts,sp.zeros(3))==U
for i,j in [(i,j) for i in range(3) for j in range(3)]:
    for H in Gs:
        assert orbit_avg(entry(i,j),H*U*H.T)==H*orbit_avg(entry(i,j),U)*H.T
print("PASS: 27 finite color label covariance controls and exact aggregate reconstruction")
