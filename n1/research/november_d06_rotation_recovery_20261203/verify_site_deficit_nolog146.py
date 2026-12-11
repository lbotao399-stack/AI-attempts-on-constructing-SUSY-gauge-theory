"""Exact noncommuting 2x2 Löwner-order implication guards. No inputs or dependencies."""
from fractions import Fraction as F
from random import Random
r=Random(146730)
def psd(m):
    a,c,b=m
    return a>=0 and b>=0 and a*b>=c*c
def square(m):
    a,c,b=m
    return (a*a+c*c,(a+b)*c,b*b+c*c)
accepted=rejected=0
for _ in range(1400):
    u,v=[F(r.randrange(0,21),20) for _ in range(2)]
    # Conjugate diag(u,v) by exact 3-4-5 rotation.
    a,c,b=(9*u+16*v)/25,12*(u-v)/25,(16*u+9*v)/25
    d=F(r.randrange(1,15),30); x,y=F(r.randrange(1,19),12),F(r.randrange(1,19),12)
    if c==0 or x==y: continue
    assert psd((a,c,b)) and psd((1-a,-c,1-b))
    A,C,B=square((a-d/2,c,b-d/2))
    if psd((x*x+d*d/4-A,-C,y*y+d*d/4-B)):
        assert psd((x+d-a,-c,y+d-b))
        accepted+=1
    else: rejected+=1
assert accepted>700 and rejected>100
print(f'{accepted} exact noncommuting shifted-square order implications, {rejected} nonqualifying premises excluded')
