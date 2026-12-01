from math import factorial
from fractions import Fraction as R
def bessel(n,b,K=80):
    t=s=(b/2)**n/factorial(n)
    for k in range(1,K+1):
        t*=(b/2)**2/(k*(n+k))
        s+=t
    r=(b/2)**2/((K+1)*(n+K+1))
    assert r<1
    return s,s+t*r/(1-r)
ct=0
for b in (R(4),R(7),R(9),R(16),R(25),R(36)):
 q=[]
 for l in range(32):
    lo,hi=bessel(l+1,b)
    lo1,hi1=bessel(l+2,b)
    q.append((l/b+lo1/hi,l/b+hi1/lo))
    assert 1-q[-1][0]<4/b
    if l: assert q[-2][1]<q[-1][0]
    ct+=1+(l>0)

# Exact coefficient fixtures for D²[P * J * action] with D(Pbar)=0.
def mul(p,q):
 out=[R(0)]*(len(p)+len(q)-1)
 for i,x in enumerate(p):
    for j,y in enumerate(q):
      out[i+j]+=x*y
 return out
def d2(p):return 2*p[2]
for seed in range(32):
 p=[R(seed+2,3),R(seed-7,4),R(seed+1,9)]
 j=[R(seed,11),R(seed+3,13),R(seed-2,17)]
 l=R(seed+3,19); ld=R(seed-6,23)
 action=[R(1),l,(ld+l*l)/2]
 direct=d2(mul(mul(p,j),action))
 out=d2(p)*j[0]+2*p[1]*j[1]+p[0]*d2(j)
 out+=2*l*p[1]*j[0]+2*l*p[0]*j[1]+(ld+l*l)*p[0]*j[0]
 assert direct==out
 ct+=1
print(f'{ct} exact rational contact bounds and full second-variation product checks')
