"""Exact coarse inequalities; no compact-contour integral is evaluated."""
from fractions import Fraction as Q

N=42
V=N**4
M=3*V-3
D=9*V-3
n=6*V
P=3*N*(N-1)
assert Q(M*P+6*N*N,2)==24112529847>10**10
assert Q(1,5644800000000000)==Q(1,10**11)/(32*N*N)<1
assert Q(4,441)>Q(1,1000)
assert 189>10**2
# K_N < 2*pi*V^(3/2)*10^(D/2) * 10^(9*(V-1)),
# discarding the inverse power (16*pi^2)^(-3V).
# 2*pi*V^(3/2) < 10^15; ceiling exponent is still <14V.
assert 10*V**2 <10**15
assert 15+(D+1)//2+9*(V-1) < 14*V < 20*V
assert 5*D-M+2*n-20*V == 105797652
assert Q(12*2,3*9)*2>1
print("PASS: literal-tree-source majorant barrier exponent 105797652")
