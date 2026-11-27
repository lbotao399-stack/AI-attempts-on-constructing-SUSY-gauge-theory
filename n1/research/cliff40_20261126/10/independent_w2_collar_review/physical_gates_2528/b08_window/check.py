from fractions import Fraction as F
from math import factorial
N=36; V=N**4; A=4*V; P=6*V; J=128
delta=F(16**(J+1),factorial(J+1))/(1-F(16,J+2))
assert delta<F(1,10**60)
eps=P*delta
assert eps<F(1,10**52)
ZabsZ=2; M=3*10**14
E=F(4)*eps*M/(1-2*eps)
assert E<F(1,10**36)
assert 4*(2*M)*E+2*E**2<F(1,10**20)
degree=12+1+6*J
u=degree//2
assert degree==781 and u==390 and 2*196-1>=u
assert 782**2*196>10**8 and 8*A==53747712
print("PASS true native Wilson polynomial relative pad, Pf/Ward degree and deterministic cubature cost")
