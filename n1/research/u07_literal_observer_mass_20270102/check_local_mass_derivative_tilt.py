"""Exact finite diagnostics for mass derivative and face-only recurrence;
not an integrated physical or multivariable running proof."""
from fractions import Fraction as Q
from itertools import product
from check_tilt_source import (mm,tr,add,sc,ident,inv,ext,words,C0,direct_sum,make_D)

def pf_derivative(A,B):
    n=len(A)
    # Dual number arithmetic in exterior algebra: first derivative of each
    # scalar exp(A_ij e_i e_j), including possible exact zero entries.
    p,dp={0:Q(1)},{}
    for i in range(n):
        for j in range(i+1,n):
            mask=(1<<i)|(1<<j)
            f={0:Q(1),mask:A[i][j]}
            g={mask:B[i][j]}
            lhs=ext(dp,f)
            rhs=ext(p,g)
            dp={k:lhs.get(k,0)+rhs.get(k,0) for k in lhs.keys()|rhs.keys()}
            p=ext(p,f)
    return p[(1<<n)-1], dp.get((1<<n)-1,Q())

C=direct_sum(C0,C0); I=ident(8)
cases=0
for t,m in product([None,Q(0),Q(1,7),Q(2,3),Q(1),Q(4),Q(9,2)],[Q(1,11),Q(1,2),Q(7,8)]):
    D=direct_sum(make_D(t),make_D(Q(2,5)))
    S=add(I,sc(-1,D))
    Dm=add(sc(m,I),sc(1-m,D))
    K=mm(S,inv(Dm))
    A=mm(C,Dm)
    # All directions commute with C; including noncommutation with D.
    for ii in [(0,1),(2,3),(4,5),(6,7),(0,1,2,3),(4,5,6,7),tuple(range(8))]:
        F=[[Q(i==j and i in ii) for j in range(8)] for i in range(8)]
        deriv=sc(Q(1,2),add(mm(F,S),mm(S,F)))
        dA=mm(C,deriv)
        assert tr(dA)==sc(-1,dA)
        p,dp=pf_derivative(A,dA)
        trk=sum(K[i][i] for i in ii)
        rows=sum(K[i][j]**2 for i in ii for j in range(8))
        assert p==words(A,[])>0
        assert dp==p*trk/2==p*m*rows/2>=0
        cases+=1

# Abstract exact recurrence upper bounds with nonvanishing face zero scalar.
rec=0
for L in (3,5,9,11):
    for A,B in product((1,2,5),(1,3,7)):
        m=Q(1,10**20); eps=Q(1,10**10); P=7
        gamma=Q(1,2*L*L)
        u1=u2=Q(0)
        # Convenient constant majorants for equations (4).
        C1=2*P*L; C2=4*P*(1+C1)
        for r in range(14):
            assert u1<=C1*eps*A*m*Q(1,L**r)
            assert u2<=C2*eps*(B+A*A)*m*m
            u0=eps*Q(1,L**(2*r))
            u1,u2=(gamma*u1+P*u0*A*m*L**r,
                    gamma*u2+P*(u0*(B+A*A)*m*m*L**(2*r)+u1*(A*m*L**r+u1)))
            rec+=1
# Demonstrate necessity of factoring the pure zero-degree scalar.
a=Q(1,1000); rho=Q(1,10); eps=Q(1,100); m=a*rho
assert eps*rho*rho == eps*m*m/(a*a) > eps*m*m
# A signed average of derivatives is insufficient for a variable q_tau.
d=[Q(1),Q(-1)]; q=[Q(1),Q(2)]
assert sum(d)==0 and sum(x*y for x,y in zip(q,d))==-1
# Weighted l1 multivariable monomial derivative at m on 2m radius.
for i,j,k in product(range(5),repeat=3):
    deg=i+j+k
    if deg:
        assert deg*m**(deg-1) <= (2*m)**deg/m
print(f"{cases} exact Pf directional mass derivatives; {rec} exact recurrence steps; scalar subtraction and variable-q counterexamples; 124 radius monomials")
