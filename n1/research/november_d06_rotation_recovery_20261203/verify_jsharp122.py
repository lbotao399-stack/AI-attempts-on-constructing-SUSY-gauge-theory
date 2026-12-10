"""Exact rational guards / Cauchy-resummation identities; not a thermal simulation."""
from fractions import Fraction as F
from math import comb,factorial
from itertools import product
def exp_up(x,n):
    assert 0<=x<n+2
    return sum(x**k/F(factorial(k)) for k in range(n+1))+x**(n+1)/factorial(n+1)/(1-x/(n+2))
E=exp_up(F(1),14); assert E<F(11,4)
q=F(91,100)
assert 4*(3-2*q*q)**2 < 39**2*(1-q*q)**3
assert F(6)*F(13,100)*exp_up(F(1,20),10)<1 # eventually kappa<=.13; fund radius .025
assert exp_up(F(1,10),10)<F(111,100)
assert exp_up(F(1,4),16)*F(7,10)<1
assert F(51,100)*4*F(101,100)**2*F(43,100)<q
assert F(1,2)*51*16*9+64<3800
assert 230**2*F(23,10**10)<F(3,250)**2
assert F(3800*230**2+8*230,10**9)<F(21,100)
assert 39*2*E/230<F(47,50)<1
# Finite arithmetic for angular expenses: true moment factor, forced derivative,
# number of label orders, circle choice, and infinite geometric majorant in h.
checks=0
for B in [10**k for k in range(2,9)]: # beta=B^3 for rational floor
    beta=B**3
    for a in [0,1,2,7,B,B**2,max(1,beta//80000)]:
        R=F(230*a,beta)+F(1,B**2)
        x=F(2*39*a,beta*R); z=x*F(11,4)
        assert z<=F(47,50) and z<=F(2*39*11*a,4*B)
        for h in range(1,32):
            term=x**h*h**h/factorial(h)
            assert term<=z**h
            checks+=1
# Multiset normalization and product geometric bound: independent of noncommuting words.
nk=0
for counts in product(range(7),repeat=4):
    h=sum(counts); ordered=1;rem=h
    den=1
    for c in counts:
        ordered*=comb(rem,c); rem-=c; den*=factorial(c)
    assert F(ordered,factorial(h))==F(1,den); nk+=1
for t in range(1,18):
    z=F(t,20)
    for n in range(13):
        assert sum(z**k for k in range(n+1))<1/(1-z) and sum(z**k for k in range(1,n+1))<=z/(1-z)
print(f"PASS: explicit magnetic/electric/Fock tube and shell guards, {checks} rational arbitrarily ordered-link Cauchy/geometric fixtures, {nk} exact roster multiplicities, 221 partial geometric sums")
