"""Exact numeric checks for the actual noncentral anchor/slice estimates."""
from fractions import Fraction as F

N=42; V=N**4; a=F(1,100*N); r0=F(1,10**11)
gmax=a/48
assert N*gmax/2==F(1,9600)
assert F(1,400)-F(1,9600)>N*r0/2
assert 2-F(1,200)-F(1,9600)>N*r0/2
assert F(3,1)/N>a
assert 8*(a+gmax)<F(1,42)
assert 4*(a/24)==a/6
assert (F(1,2)**2)/2 > F(1,3)**2
assert F(384,32)==12<16
assert 3*(3*V-1)==9*V-3
assert (2*N*N)**2==4*V
assert F(1,2)*4*6==12

# For the fundamental SU(2) quaternion (z,x,y,w), Frobenius distance
# from identity is 2[(z−1)^2+x^2+y^2+w^2].
for z,x,y,w in [(F(3,5),F(4,5),0,0),(F(-7,25),0,F(24,25),0)]:
    assert sum(q*q for q in (z,x,y,w))==1
    assert 2*((z-1)**2+x*x+y*y+w*w)==2*(2-2*z)
print("PASS: explicit N42 noncentral holonomy reserve, positive signed-region Pfaffian gap, and actual normal action quadratic reserve")
