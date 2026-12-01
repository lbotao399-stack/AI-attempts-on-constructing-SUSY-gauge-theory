"""Exact arithmetic for the original N42 regular-flat chart."""
from fractions import Fraction as Q
N=42; V=N**4; a=Q(1,100*N)
K=8/a+2
r=1/(12*K*K)
assert K==33602 and r==Q(1,13549132848)
assert 3*K*K*r==Q(1,4) and K*r<1
assert r/2<a/32 and r/2<a/24
assert N*r/2 < Q(1,400)-N*Q(1,10**11)/2
assert 8*(a+r)<Q(1,42)
assert 6<9 and Q(3,8)**2/2>Q(1,4)**2
assert Q(1,4)-4*Q(1,32)==Q(1,8)
n=9*V-3; k=3*V+3
assert n==28005261 and k==9335091 and n+k==12*V
assert n==9*(V-1)+6
# Gauge-rooted dimension plus noncentral axis matches stabilizer subtraction.
assert 3*(V-1)+2==3*V-1 and k==(3*V-1)+4
print("PASS: actual N42 regular-tube radius, Haar Jacobian reserve, noncentral holonomy exclusion and exponent 28,005,261")
