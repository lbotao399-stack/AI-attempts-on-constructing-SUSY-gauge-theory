#!/usr/bin/env python3
"""Exact rational-complex fixtures; not integration of the Wilson measure."""
from sympy import I, Matrix, Rational as F, eye, zeros, simplify, kronecker_product

def su2(a,b,c,d):
    return Matrix([[a+I*b,c+I*d],[-c+I*d,a-I*b]])

def mean(vals, probs):
    return sum((p*v for p,v in zip(probs,vals)),zeros(vals[0].rows,vals[0].cols))

checks=0
def eq(a,b):
    global checks
    for x in (a-b):
        assert simplify(x)==0, (a,b)
        checks+=1

u=su2(F(24,25),F(7,25),0,0)
v=su2(F(35,37),0,F(12,37),0)
C=su2(0,0,0,1)
Q=su2(F(3,5),0,0,F(4,5))
L=su2(0,1,0,0)
R=su2(F(4,5),0,F(3,5),0)
ws=[eye(2),u,v]
ps=[F(3,10),F(1,5),F(1,2)]
B=mean(ws,ps).applyfunc(simplify)
a=F(2,3)
T=C.H*Q
H=L*R
lift=lambda w: (C*w*B.inv()*a*T).applyfunc(simplify)
eq(mean([lift(w) for w in ws],ps), a*Q)
eq(Matrix([[sum(p*(lift(w)*H).trace() for p,w in zip(ps,ws))]]),
   Matrix([[a*(Q*H).trace()]]))
for w in ws:
    w1=R*w*R.H
    C1=L*C*R.H
    B1=R*B*R.H
    T1=R*T*R.H
    eq(C1*w1*B1.inv()*a*T1,L*lift(w)*R.H)
for w in ws:
    eq((C*w).H*(C*w),eye(2))
# For coincident fundamental/anti-fundamental factors, the singlet stays fixed
# as the complement receives the spin-one heat mean.
S=Matrix([1,0,0,1]); P0=S*S.T/2; P1=eye(4)-P0
D=lambda U: kronecker_product(U,U.conjugate())
BB=mean([D(w) for w in ws],ps).applyfunc(simplify)
A=P0+F(5,13)*P1
for w in ws:
    eq(D(w)*P0,P0)
fused=mean([(D(C*w)*BB.inv()*A*D(T)).applyfunc(simplify) for w in ws],ps)
eq(fused,A*D(Q))
eq(fused*P0,P0)
unfused=mean([D(lift(w)).applyfunc(simplify) for w in ws],ps)
assert any(simplify(x)!=0 for x in unfused*P0-P0)
checks+=1
# Mixed response of an exponential tilt at the origin, and the normalizer
# contacts for the inverse. Arbitrary rational scalar scores.
s=[F(2,3),-F(4,5),F(7,8)]
t=[F(7,11),F(8,13),-F(2,9)]
h=[F(2,3),F(1,7),F(3,8)]
E=lambda z:sum(p*q for p,q in zip(ps,z))
def ctr(z): return [q-E(z) for q in z]
U=mean([w*x for w,x in zip(ws,ctr(s))],ps)
V=mean([w*x for w,x in zip(ws,ctr(t))],ps)
st=[x*y for x,y in zip(ctr(s),ctr(t))]
K=mean([w*(x+y) for w,x,y in zip(ws,ctr(h),ctr(st))],ps)
Bi=B.inv()
Ui=-Bi*U*Bi; Vi=-Bi*V*Bi
Ki=Bi*U*Bi*V*Bi+Bi*V*Bi*U*Bi-Bi*K*Bi
eq(U*Bi+B*Ui,zeros(2))
eq(V*Bi+B*Vi,zeros(2))
eq(K*Bi+V*Ui+U*Vi+B*Ki,zeros(2))
# Signed fine histories have unequal Q and signed coefficients.
sign=[F(7,2),-F(3,2)]
Qs=[Q,L]
ret=[]
for J in Qs:
    ret.append(mean([(C*w*Bi*a*C.H*J).applyfunc(simplify) for w in ws],ps))
eq(mean(ret,sign),a*mean(Qs,sign))
print(f'{checks} exact scalar matrix-entry and obstruction checks passed')
