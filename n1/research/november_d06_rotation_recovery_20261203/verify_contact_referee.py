"""Independent exact finite algebra sentinels. No Wilson-law simulation."""
from itertools import combinations
from sympy import Matrix, diag, eye, symbols, simplify, Rational as Q, zeros, Integer, expand

def gamma(A):
    sectors=[Matrix([[Integer(1)]])]
    for k in range(1,A.rows+1):
        sets=list(combinations(range(A.rows),k))
        sectors.append(Matrix([[A.extract(i,j).det() for j in sets] for i in sets]))
    return diag(*sectors)

t=symbols('t',real=True)
I=eye(3)
A=Matrix([[3,1,0],[1,2,1],[0,1,2]])
assert all(A[:k,:k].det()>0 for k in (1,2,3))
B=A*A; inv=A.inv()
for inds in ((0,), (0,2), (0,1,2)):
    E=I[:,list(inds)]; f=E*E.T
    H=inv*f*inv
    g=gamma(inv)*gamma(B+t*f)*gamma(inv)
    assert (g-gamma(I+t*H)).applyfunc(expand)==zeros(8)
    M=g.diff(t).subs(t,0)
    Q2=gamma(I+t*H**2).diff(t).subs(t,0)
    assert g.diff(t,2).subs(t,0)==M**2-Q2
    c=Q(2,5)
    assert H**2-c*H==inv*E*(E.T*B.inv()*E-c*eye(len(inds)))*E.T*inv
    assert (H**2-c*H).rank()<=len(inds)
    # non-diagonal positive trace-one state, different from occupation trace
    v=Matrix([1,2,3,4,5,6,7,8]); R=eye(8)+v*v.T; R=R/R.trace()
    mean=(R*M).trace(); Z=(R*g).trace()
    log_hess=(Z.diff(t,2)-Z.diff(t)**2).subs(t,0)
    assert Z.subs(t,0)==1 and log_hess+(R*Q2).trace()==(R*M**2).trace()-mean**2

for b,r in ((Q(3,2),Q(1,2)),(Q(5,3),Q(1,3)),(Q(2),Q(1,2))):
    sh, ch=(1/r-r)/2,(1/r+r)/2
    c,d=(b-ch)/(2*b*sh),1/(2*b)
    assert (b-r)/(2*b*sh)==c+d
    assert -6*(c+d)**2+2*d*6*(c+d)==6*(d*d-c*c)

N=10
lam=[Q(1),Q(1),Q(3,4),Q(1,4)]
T=Matrix([[1,1,-1,2],[1,-1,0,-2],[-1,0,3,1],[2,-2,1,0]])
Z=sum(x**N for x in lam)
m=sum(x**N*T[i,i] for i,x in enumerate(lam))/Z; T=T-eye(4)*m
def term(i,j,t):
    return lam[i]**(N-t)*lam[j]**t*T[i,j]**2/Z
for t0 in range(N//2+1):
    fw=sum(term(i,j,t0) for i in range(4) for j in range(4) if lam[i]>=lam[j])
    rev=sum(term(i,j,t0) for i in range(4) for j in range(4) if lam[i]<lam[j])
    mid=sum(term(i,j,N//2) for i in range(4) for j in range(4))
    assert fw+rev==sum(term(i,j,t0) for i in range(4) for j in range(4))
    assert 0<=rev<=mid
print("PASS: 3 exterior rank profiles (all 8 occupation states), 3 temporal origins, 6 thermal orientation comparisons (ties present)")
