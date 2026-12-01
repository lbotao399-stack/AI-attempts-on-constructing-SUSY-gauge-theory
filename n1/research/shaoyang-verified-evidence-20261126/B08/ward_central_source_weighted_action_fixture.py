"""Exact arithmetic for central sixth-channel action-swap weighted moments."""
from fractions import Fraction as F
from math import prod
N=42; V=N**4; rc=F(1,10**11); r=rc/4
lam=1-1764*rc; h=lam*F(4,441); d=9*(V-1)
T=F(9*N*N,16)/lam*sum(64*i+F(16,i) for i in range(1,22))
assert all((2*i+1)**4-(2*i-1)**4==64*i**3+16*i for i in range(1,22))
assert V==3111696 and d==28005255
assert T<14727298 and T+4/h<4000**2
assert 1-((d+7)//2)*(1-lam)>F(3,4)
u=lambda k:F(prod(6+2*i for i in range(k)))/(lam*V)**k
Y={0:F(1),2:T,3:T*4000}
B=F(4,3)
for planes, cap in ((3,F(11,2000)),(6,F(11,1000))):
    L0=F(3*planes,4)/lam
    L={0:L0,2:L0*(T+2/h),3:L0*(T+2/h)*4000}
    W=lambda i,j:2*u(i)*L[j]+(8*u(i+1)+F(2,3)*u(i+2))*Y[j]
    price=B*(F(V,6)*r*r*W(1,0)+F(V,24)*W(2,0)+
             24*r*W(0,2)+2*r*r*W(0,3))
    assert price<cap
    print(f"{planes} planes: exact price < {cap}, display {float(price):.12g}")
# Independent scalar Wick specialization of the matrix trace formula.
A=F(3,2); C=F(2,3)
assert A*((C*C)+2*C*C)+4*A*C*C+8*A*C*C==15*A*C*C
assert 4*21*3==252
print("exact lattice shell, Wick multiplicities, and physical trace prefactor: pass")
