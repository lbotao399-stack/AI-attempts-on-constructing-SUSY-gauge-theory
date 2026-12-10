"""Exact complex-quaternion polar algebra and rational guards, not a physical simulation."""
from fractions import Fraction as F
from itertools import product
from math import factorial
def mul(a,b):
    w,x,y,z=a; W,X,Y,Z=b
    return (w*W-x*X-y*Y-z*Z,w*X+x*W+y*Z-z*Y,w*Y-x*Z+y*W+z*X,w*Z+x*Y-y*X+z*W)
def n2(a):return sum(x*x for x in a)
def conj(a):return (a[0],-a[1],-a[2],-a[3])
# Rational hyperboloid (cosh,sinh) pairs; rational unit u by stereographic data.
def unit(a):
    t=sum(x*x for x in a)
    return ((1-t)/(1+t),*(2*x/(1+t) for x in a))
count=0
for t in [F(0),F(1,100),F(1,60),F(1,40),F(1,25),F(1,10)]:
    c=(1+t*t)/(1-t*t);s=2*t/(1-t*t)
    assert c*c-s*s==1 and c>=1
    for a in product([F(0),F(1,3),F(-2,5)],repeat=3):
        u=unit(a);assert n2(u)==1
        for axis in [(0,1,0,0),(0,0,1,0),(0,0,0,1)]:
            p_real=(c,0,0,0);p_im=tuple(s*x for x in axis)
            g_real=mul(p_real,u);g_im=mul(p_im,u)
            assert g_real==tuple(c*x for x in u) and n2(g_real)-n2(g_im)==1
            assert mul(g_real,conj(u))==p_real and mul(g_im,conj(u))==p_im
            count+=1
assert F(50,47)<F(104,100)**2
assert F(1,2)*51*16*F(104,100)**2+64<510
delta=F(3,400000000)
assert 230**2*F(223,100)*delta<F(3,100)**2
assert (510*230**2+8*230)*delta<F(21,100)
assert delta<F(1,2800) and delta==F(15,2)/10**9
def exp_upper(x):
    n=15
    return sum(x**k/factorial(k) for k in range(n+1))+x**(n+1)/factorial(n+1)/(1-x/(n+2))
assert 8*exp_upper(F(12,100))<10
assert 6*F(13,100)*exp_upper(F(18,100))<1
print(f"{count} exact quaternion polar decompositions plus rational tube, magnetic, and shell guards")
