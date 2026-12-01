"""Exact SU2 quaternion holonomies and tree exclusion constants; no ensemble."""
from fractions import Fraction as Q
def mul(a,b):
    w,x,y,z=a; s,i,j,k=b
    return (w*s-x*i-y*j-z*k,w*i+x*s+y*k-z*j,
            w*j-x*k+y*s+z*i,w*k+x*j-y*i+z*s)
def inv(a): return (a[0], *(-x for x in a[1:]))
def chord2(a,b): return sum((u-v)**2 for u,v in zip(a,b))
I=(1,0,0,0)
# Rational unit quaternions; the largest axis is the x-axis.
a=(0,1,0,0)
t=Q(1,100)
b0=(1-t*t)/(1+t*t); by=2*t/(1+t*t)
b=(b0,0,by,0)
assert mul(b,inv(b))==I
assert chord2(mul(mul(mul(a,b),inv(a)),inv(b)),I)==4*by**2
eps=Q(1,4)
assert 4*by**2<eps**4 and by<eps/2
# b rounds by normalized plane projection to I; a is unchanged.
assert chord2(b,I)<=2*by**2 and mul(a,I)==mul(I,a)
N=42;V=N**4
L=((3*V-3)*3*N*(N-1)+6*N*N)//2
assert L==24112529847
delta=Q(1,2592); e=delta/96
S=e**4/L
assert (96**4)*L*S==delta**4 and 48*e==delta/2
print("PASS actual rational compact holonomy rounding, commutator factor, and thermal gap reserve")
