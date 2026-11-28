from fractions import Fraction as F
from math import factorial
from hashlib import sha256
from pathlib import Path
import argparse, json, numpy as np
p=argparse.ArgumentParser()
p.add_argument('coherent',type=Path); p.add_argument('ward',type=Path)
a=p.parse_args()
assert sha256(a.coherent.read_bytes()).hexdigest()=='2957edc0d24f105e3a76027259bd089a6a7ae08cb2b47fe95d146829b0970de3'
assert sha256(a.ward.read_bytes()).hexdigest()=='888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d'
pauli=[np.array(x) for x in [[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]]]
O=np.zeros((2,2)); ep=np.array([[0,1],[-1,0]])
C=np.block([[O,ep],[ep,O]])
g=[np.diag([1,1,-1,-1])]+[np.block([[O,1j*x],[-1j*x,O]]) for x in pauli]
assert np.array_equal(C.T,-C) and np.array_equal(C@C,-np.eye(4))
for u in g: assert np.array_equal(u.T@C,-C@u)
for i,j in [(1,2),(1,3),(2,3)]:
 B=g[i]@g[j]; s=B[:2,:2]
 assert np.array_equal(s,B[2:,2:]) and np.array_equal(s.conjugate()@ep,ep@s)
assert np.array_equal((-C)[2:,:2]@ep,np.eye(2))
dim=sum((j+1)**2 for j in range(13)); assert dim==819
r=F(1,8*dim); assert 4*r*dim==F(1,2)
e=F(271829,100000)
assert sum(F(1,factorial(j)) for j in range(13))+F(1,factorial(13))*F(14,13)<e
assert e**96<10**42
E=r*r*F(1,2)*F(1,10**42)*F(1,216*8)
assert E>F(6,10**54)
def Iup(m,k=40):
 S=lambda j:F(4**(2*j+m),factorial(j)*factorial(j+m))
 return sum(S(j) for j in range(k+1))+S(k+1)/(1-F(16,(k+2)*(m+k+2)))
rho=4*F(34,33**2)
p32=648*e**8*F(33**2,4)*Iup(33)/(1-rho)
assert rho<F(1,8) and p32<F(1,10**8)
assert (F(36,35))**6/F(8)<F(1,4)
mom=34**6+F(4,3)*35**6/F(10**8); assert mom<2*10**9
A=648*16*4; D=F(A*A,216)*mom; assert D<2*10**16
assert E*E/D>F(1,10**123)
assert F(1,10**369)/(9216**2)>F(1,10**377)
print(json.dumps(dict(E_one_reflected_row_strict_lower=float(E),D_one_reverse_row_upper=float(D),G1_original_strict_1e_neg=123,G3_original_strict_1e_neg=377,TV_not_used=True)))
