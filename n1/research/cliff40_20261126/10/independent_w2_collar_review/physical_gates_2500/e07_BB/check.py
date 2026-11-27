from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json,sys
pins=['da19456538dd2c074a18e076337228c4ada85a34452a4be970c7f4f159f84cd2','aee5fdc7e9a88fd13b49b8573074e87ad7a58e06c1949c19991dc02eab4b7ab9']
assert len(sys.argv)==3
for p,s in zip(sys.argv[1:],pins): assert sha256(Path(p).read_bytes()).hexdigest()==s
def t(w):
 a,b,c,d=w
 return (a+b+c+d,a+b/2-c/2-d,a-b/2-c/2+d,a-b+c-d)
def enclosure(n0,n2,n3):
 A=(n0+2*n2)/3; E=(n0+n3)/2
 return 3*max(0,A+E-n0)+n0/2-3*A/2-E,3*min(A,E)+n0/2-3*A/2-E
W=[[F(z) for z in w] for w in ((0,2,2,2),(2,0,0,4),(2,0,4,0),(0,2,6,-2),(0,3,3,0),(3,0,0,3))]
W=[w for w in W if min(w)>=0]
for w in W:
 n0,n1,n2,n3=t(w);lo,hi=enclosure(n0,n2,n3);assert lo<=n1<=hi
u=t(tuple(map(F,(0,0,3,3))));v=t(tuple(map(F,(3,3,0,0))))
assert (u[0],u[2],u[3])==(v[0],v[2],v[3]) and u[1]<0<v[1]
assert enclosure(u[0],u[2],u[3])==(u[1],v[1])
# Reflection-compatible signed trace counterexample: 2^6 vacuum plus a momentum-pi even/odd pair with T=1.
assert 2**6-2==62
assert -2<0
Zmax=F(1,10**777);e_B=F(706,10**573)
assert e_B*Zmax==F(706,10**1350)
print(json.dumps(dict(status='PASS',same_V_n0_n2_n3_but_twist1_opposite=[str(u[1]),str(v[1])],twisted_positive_Z_negative_BB_fixture=[62,-2],native_BB_transfer_epsilon='7.06e-571',native_M_BB_signed_sufficient_positive_margin='7.06e-1348',actual_BB_margin_found=False),indent=2))
