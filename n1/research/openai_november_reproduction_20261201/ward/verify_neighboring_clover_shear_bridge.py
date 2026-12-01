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
