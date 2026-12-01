"""Exact bookkeeping for the conditional fixed-N42 source threshold."""
from fractions import Fraction as F
from math import prod
N=42; V=N**4; d=9*(V-1); D=d+6
rc=F(1,10**11); r=rc/4; lam=1-8820*rc
h=lam*F(4,441); k=6*V-1
assert k<19_000_000 and D==9*V-3
assert F(d+6,2)*(1-lam)/lam<F(5,4)
assert F(prod(6+2*j for j in range(4)),1)/(lam*V)**4<1
assert F(prod(d+2*j for j in range(4)),1)/h**4<(4*10**9)**4
assert 3**7*(2+(4*10**9)**4)<10**45
assert 4*36*(72+128*3*k)<10**15
A0=2304
assert A0==4*36*16
CH=39045514125779280
assert CH*(2*r)**2<F(1,2)
assert 2*CH<10**17
rows=[
    10**15*2*4*2,
    2*CH*A0*4*3,
    A0*4*(F(V,3)+F(V,6)+24+8),
    A0, A0, A0, A0*28,
    207*2*528,
]
caps=[10**17,10**23,10**12,10**5,10**5,10**5,10**5,10**6]
assert all(cost<cap for cost,cap in zip(rows,caps))
assert sum(caps)*10**45<10**70
assert F(16,8)==2
assert (F(1,40)+F(203,8122))/(1-F(1,8122))==F(1,20)
print("PASS: central ledger, exact common factor 16/8, and matched 1/20 target")
