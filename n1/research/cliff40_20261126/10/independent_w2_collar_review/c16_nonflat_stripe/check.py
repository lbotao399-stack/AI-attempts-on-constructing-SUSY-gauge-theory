from fractions import Fraction as F
def q(*a):return tuple(map(F,a))
def mul(x,y):
    a,b,c,d=x;e,f,g,h=y
    return a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e
def inv(x):return (x[0],*[-a for a in x[1:]])
def conj(g,x):return mul(mul(inv(g),x),g)
A=q(0,0,0,1); B=q(0,1,0,0); V=q(F(3,5),0,0,F(4,5))
phi=q(F(5,13),F(12,13),0,0); I=q(1,0,0,0)
assert conj(A,V)==V and conj(A,I)==I and conj(A,B)==inv(B)
assert conj(A,mul(phi,V))==mul(inv(phi),V)
assert conj(A,mul(B,V))==tuple(-a for a in mul(B,V))
assert mul(B,V)!=mul(V,B)
assert conj(A,B)!=B   # arbitrary exterior B would break invariance
# Condition on the same field/stratum: two tags have scores +/- 3/5.
tags=[F(3,5),F(-3,5)]
mu=sum(tags)/2; ss=sum(x*x for x in tags)/2
assert mu==0 and ss==F(9,25)>mu**2
assert 16**4//2==32768
print('PASS exact quaternion orientation, exterior countercase, 32768 stripe, conditional square loss 9/25')
print('actual |bare mass score| bound:',6*48**4*2592)
