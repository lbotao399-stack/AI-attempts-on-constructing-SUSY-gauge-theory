#!/usr/bin/env python3
"""Exact quaternionic noncommuting finite Fock and principal-pivot reference checks."""
from fractions import Fraction as Q
from itertools import combinations
from functools import lru_cache, reduce
import sympy as s

def rat(x): return Q(int(s.numer(x)),int(s.denom(x)))
def add(a,b):
    r=dict(a)
    for k,v in b.items(): r[k]=r.get(k,Q(0))+v
    return {k:v for k,v in r.items() if v}
def scale(a,c):return {k:v*c for k,v in a.items() if v*c}
def car(i,addslot,v):
    r={}
    for k,x in v.items():
        if bool(k&(1<<i)) == addslot:continue
        r[k^(1<<i)]=x*(-1)**((k&((1<<i)-1)).bit_count())
    return r
def create(f,v):return reduce(add,(scale(car(i,True,v),x) for i,x in enumerate(f)),{})
@lru_cache(None)
def pf_tuple(A):
    if not A:return Q(1)
    return sum((-1)**(j+1)*A[0][j]*pf_tuple(tuple(tuple(A[a][b] for b in range(len(A)) if b not in (0,j)) for a in range(len(A)) if a not in (0,j))) for j in range(1,len(A)))
def pf(A):return pf_tuple(tuple(tuple(map(rat,row)) for row in A.tolist()))
def giv(i,j,a,b):
    R=s.eye(4);R[i,i]=R[j,j]=s.Rational(a);R[i,j]=-s.Rational(b);R[j,i]=s.Rational(b);return R
J2=s.Matrix([[0,1],[-1,0]]);J=s.diag(J2,J2,J2,J2);Gamma=s.diag(1,1,1,1,-1,-1,-1,-1);C=-J*Gamma
Pp=s.diag(1,1,1,1,0,0,0,0);Pm=s.eye(8)-Pp
checks=0
for ang in [0,1,2]:
    rotations=[('3/5','4/5'),('5/13','12/13'),('8/17','15/17')]
    O=s.eye(4)
    for k,(i,j) in enumerate([(0,2),(1,3),(0,3),(0,1)]):
        a,b=rotations[(ang+k)%3];O=O*giv(i,j,a,b)
    U=s.kronecker_product(O,s.eye(2)); Pi=U*s.diag(1,1,1,1,0,0,0,0)*U.T
    assert Pi*Pi==Pi and Pi*Pp!=Pp*Pi
    for lam in [list(map(s.Rational,['1/7','2/5','1/3','3/4'])),list(map(s.Rational,['1/3','1/2','1/5','2/3']))]:
        T=U*s.diag(1/lam[0],1/lam[0],1/lam[1],1/lam[1],lam[2],lam[2],lam[3],lam[3])*U.T
        G=U*s.diag(*[x for y in lam for x in (y,y)])*U.T
        assert T*J==J*T and G*Pi==Pi*G
        vac={0:Q(1)};state=vac
        for i in range(4):
            old=state;pair=create(list(map(rat,U[:,2*i])),create(list(map(rat,U[:,2*i+1])),old))
            state=add(scale(old,rat(lam[i])),pair) if i<2 else add(old,scale(pair,rat(lam[i])))
        A=T[:4,:4];B=T[:4,4:];D=T[4:,4:];S=D-B.T*A.inv()*B
        K=A.inv().row_join(-A.inv()*B).col_join((B.T*A.inv()).row_join(S));W=K*C.inv()
        assert W.T==-W and K.T==Gamma*K*Gamma
        p=rat(lam[0]*lam[1])*pf(A*J[:4,:4]);assert p>0 and state.get(15,Q(0))==p
        def X(i,v):
            if i<4:return scale(car(i^1,True,v),(-1)**(i%2))
            return car(i,False,v)
        for k in range(9):
            for I in combinations(range(8),k):
                w=state
                for i in reversed(I):w=X(i,w)
                got=w.get(15,Q(0))
                want=Q(0) if k%2 else p*pf(W.extract(I,I))
                assert got==want,(ang,lam,I,got,want)
                checks+=1
        E=(s.eye(8)+K).inv();QG=Pi*G*(s.eye(8)+G).inv()*Pi+(s.eye(8)-Pi)*(s.eye(8)+G).inv()*(s.eye(8)-Pi)
        assert E==Pp-Gamma*QG and QG==(s.eye(8)+T).inv()
        assert (s.eye(8)+K).det()*A.det()==(s.eye(8)+T).det()
        assert pf(C*E)>0 and p/pf(C*E)==rat(s.prod(1+x for x in lam))
        checks+=5
print(f'{checks} exact noncommuting paired Fock, local pivot and scalar tests passed')
