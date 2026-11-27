from fractions import Fraction as F
from math import factorial
v=F(2,25); lam=48
assert sum((lam*v)**i/factorial(i) for i in range(21))>46
assert F(28,100)**2<v and F(142,100)**2>2
assert F(177,100)**2<F(314,100) and 7**2>48
t0=F(1,46)*(v/lam+F(1,lam**2))/F(28,100)
lower=F(177,100)/(2*48*7)-t0
assert lower>0 and F(142,100)*t0/lower<F(1,10)
assert 1-F(23,25)**2<F(49,125)**2
c=F(9,10)*F(314,100)/(4*F(49,125))
assert c**5>18>14
assert sum((i+1)**2 for i in range(0,13,2))==455
def mul(v,w):
    a,b,c,d=v;e,f,g,h=w
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def inv(v):return (v[0],-v[1],-v[2],-v[3])
r=(0,0,0,1); q=(F(3,5),0,0,F(4,5))
assert mul(q,inv(r))[0]==mul(inv(q),r)[0]==q[3]
assert mul(tuple(-x for x in q),inv(r))[0]==-q[3]
print("PASS actual wrapped Wilson exterior, five-band amplification >18, local Pf degree/dimension")
