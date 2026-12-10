from fractions import Fraction as F
from math import factorial
g=F(1,2)*F(11,10)*F(101,100)**2; d=F(43,100)
assert F(199,200)*F(99,100)-4*g*d>F(1,50)
assert F(1,2)*11*16*F(104,100)**2+64<160
# rigorous rational exp bounds, small positive args
def exp_bounds(x,n=16):
    s=sum(x**i/factorial(i) for i in range(n+1))
    tail=x**(n+1)/factorial(n+1)/(1-x/F(n+2))
    return s,s+tail
assert F(301,100)*exp_bounds(F(188,1000))[1]<F(365,100)
assert F(73,10)*exp_bounds(F(1))[1]/20<F(994,1000)
assert F(7,10)*exp_bounds(F(1,3))[1]<1
assert 400*F(223,100)*F(1,10**6)<F(3,100)**2
assert F(20,700)<F(3,100)
δ=F(5,1000000)
assert (64000+160)*δ==F(3208,10000)
assert exp_bounds(F(2))[0]>F(347,50)
assert F(3,7000)>16*δ+3*δ**2/4
# Check independently geometric bound from factorial and h!≥(h/e)^h for small exact h.
ng=0
for A in range(1,24):
  for B in (80,400,2000):
    R=20*F(A,B)+F(1,20)
    z=F(73,10)*exp_bounds(F(1))[1]*A/(B*R)
    assert z<F(994,1000)
    for h in range(1,21):
      assert ((F(73,10)*A/(B*R))**h * F(h**h,factorial(h)))<=z**h
      ng+=1
print(f"independent exact {ng} derivative guards, strict angular/tube/rate inequalities PASS")
