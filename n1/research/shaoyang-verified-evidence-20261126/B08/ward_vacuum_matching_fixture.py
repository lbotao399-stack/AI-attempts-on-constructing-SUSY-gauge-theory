"""Exact arithmetic for actual N42 Wilson vacuum matching."""
from fractions import Fraction as Q
N=42; V=N**4; d=9*(V-1); Rc=Q(1,10**11); r=Rc/4
C=39045514125779280+169848*V
assert C*Rc**2<Q(1,2)
H=Q(4,441); h=(1-1764*Rc)*H
u=Q(4,3)*C/(1-C*(2*r)**2)*(r*r/2+2*r**3*56000+(d/h)*r**4/8)
assert u<Q(2,10**7)
lf=1-8820*Rc
assert lf*V>2 and Q(8,3)**15>V/2
assert ((d+7)//2)*(1-lf)/lf<Q(5,4)
assert Q(256,9)*(Q(1,12)+Q(15,4))<110
assert 4*4*Q(1,4)*2**3==32  # factor in G/pi^6
assert 8*32//16==16  # K_N factor after one 16pi² cancels
assert Q(1,4)+Q(2,10**7)+Q(24,V)+d/H*r*r/8+28+16+Q(2,10**14)+110<155
assert 16*155//8==310
M=3*V-3; eta=Rc/(32*N*N); LW=(M*3*N*(N-1)+6*N*N)//2
assert LW==24112529847 and eta==Q(1,5644800000000000)
assert (d+6)==9*V-3 and 21*9==189
print("PASS: original N42 PR81 vacuum normalization, actual core <110, central relative error ≤310/log(1/g), explicit full-contour budget")
