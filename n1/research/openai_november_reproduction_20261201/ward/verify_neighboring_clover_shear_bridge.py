"""Exact quaternion ordered-leaf occurrences and linear Abelian node/stencil."""
from fractions import Fraction as Q
from itertools import product

def mul(a,b):
    p,x,y,z=a; q,u,v,w=b
    return (p*q-x*u-y*v-z*w,p*u+x*q+y*w-z*v,
            p*v+y*q+z*u-x*w,p*w+z*q+x*v-y*u)
def conj(a): return (a[0],-a[1],-a[2],-a[3])
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def neg(a): return tuple(-x for x in a)
def sub(a,b): return add(a,neg(b))
def sim(a,h): return mul(mul(a,h),conj(a))
def qt(xs):
    n=sum(x*x for x in xs)+1
    return (Q(2,n)-1, *(Q(2*x,n) for x in xs))
units=[qt(x) for x in [(-1,1,0),(2,-1,1),(0,2,0),(-2,-1,4),(0,0,0)]]
gens=[(0,1,0,0),(0,0,1,0),(0,0,0,1)]
checks=0
for A,U,B,g,sgn in product(units,units,units,gens,[-1,1]):
    # Direct derivative of literal links in the middle of A and B.
    if sgn==1:
        V=U; dV=mul(g,U); R=sim(A,g)
    else:
        V=conj(U); dV=neg(mul(V,g)); R=neg(sim(mul(A,V),g))
    P=mul(mul(A,V),B)
    direct=mul(mul(A,dV),B)
    assert direct==mul(R,P)
    a,b,c=R[1:]; x,y,z=P[1:]; q=P[0]
    vector=(q*a+b*z-c*y,q*b+c*x-a*z,q*c+a*y-b*x)
    assert direct[1:]==vector
    leading=R[1:]
    assert tuple(x-y for x,y in zip(vector,leading))==mul(R,sub(P,(1,0,0,0)))[1:]
    checks+=3
# A clover vector node, but a nonzero endpoint-summed derivative.
A1=(0,1,0,-1)
D=lambda z: tuple(Q(z[(j+1)%4]-z[(j-1)%4],2) for j in range(4))
F=D(A1)
assert F[1]==0
assert tuple(-x for x in D(F))==A1
assert 2*(-D(F)[1])==2
print(f'{checks+3} exact ordered quaternion, neighbor split and transverse node checks')

# Test exact spatial inversion for full clovers and link derivatives
# of their original quadratic product, on a noncommuting periodic field.
L=3
sites=list(product(range(L),repeat=3))
def point(x,i,d): return tuple((x[j]+(d if i==j else 0))%L for j in range(3))
def inv(x): return tuple(-y%L for y in x)
U={(x,i):units[(7*x[0]+x[1]*x[2]+2*x[1]+3*i+x[0]*i)%len(units)]
   for x in sites for i in range(3)}
UI={(x,i):conj(U[point(inv(x),i,-1),i]) for x in sites for i in range(3)}
Z=(0,0,0,0)
I=(1,0,0,0)
def leaf(U,x,path,E=None,g=None):
    P,DP=I,Z
    for i,s in path:
        y=point(x,i,s)
        e=(x,i) if s==1 else (y,i)
        V=U[e] if s==1 else conj(U[e])
        dV=(mul(g,V) if s==1 else neg(mul(V,g))) if e==E else Z
        P,DP=mul(P,V),add(mul(DP,V),mul(P,dV))
        x=y
    return P,DP
def clover(U,x,i,j,E=None,g=None):
    p=[(i,1),(j,1),(i,-1),(j,-1)]
    V,DV=Z,Z
    for k in range(4):
        v,dv=leaf(U,x,p[k:]+p[:k],E,g)
        V,DV=add(V,v),add(DV,dv)
    return V[1:],DV[1:]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def shear_diff(U,E,g):
    out=0
    for x in sites:
        a,da=clover(U,x,0,2,E,g)
        b,db=clover(U,x,1,2,E,g)
        out+=dot(a,db)+dot(da,b)
    return out
ichecks=0
for x in sites:
    for i,j in [(0,1),(0,2),(1,2)]:
        assert clover(UI,x,i,j)[0]==clover(U,inv(x),i,j)[0]
        ichecks+=1
for x in sites[::5]:
    for i,g in product(range(3),gens):
        E=(x,i)
        EP=(point(inv(x),i,-1),i)
        assert shear_diff(UI,E,g)==shear_diff(U,EP,neg(sim(U[EP],g)))
        ichecks+=1
print(f'{ichecks} exact noncommuting spatial inversion checks on full clovers and shear link gradients')

import sympy as s
ii=s.I
p1=s.Matrix([[0,1],[1,0]])
p2=s.Matrix([[0,-ii],[ii,0]])
p3=s.diag(1,-1)
G=[s.kronecker_product(p3,p2),s.kronecker_product(p1,s.eye(2)),
   s.kronecker_product(p2,s.eye(2)),s.kronecker_product(p3,p1)]
C=G[1]*G[3]; S=ii*G[0]; R0=-C*G[0]
for j in range(4):
    assert C*G[j]*C.inv()==-G[j].T
    assert S*G[j]*S.inv()==(G[j] if j==0 else -G[j])
assert S.T*C*S==C and S.det()==1
assert S.conjugate()*R0==R0*S
for t in [-1,1]:
    Ps=(s.eye(4)+t*G[0])/2
    assert Ps*S==ii*t*Ps
    assert s.conjugate(-ii*t)*(ii*t)==-1
print('15 exact charge, inversion and same-spin reflected phase checks')
