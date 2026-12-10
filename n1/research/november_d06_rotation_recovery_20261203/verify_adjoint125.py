"""Independent exact radial interpolation, small-ball costs and adaptive packing fixtures."""
from fractions import Fraction as F
from itertools import product
from math import comb
K=[2473942300578,-27769364226720,135268495417440,-373501629325440,639456528110400,-695189459188224,468737952883200,-179243548323840,29767090129920]
def mom(k): return (1-F(1,2)**(k+1))/(k+1)
for k in range(9):
    assert sum(c*mom(k+j) for j,c in enumerate(K)) == int(k==0)
def mul(p,q):
    a=[F(0)]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):a[i+j]+=x*y
    return a
def pw(p,n):
    ans=[1]
    for _ in range(n):ans=mul(ans,p)
    return ans
nword=0
for d in range(5):
  for u in range(-2,3):
    for v in range(-2,3):
      for H in [F(1,16),F(1,3),F(1,2)]:
        # P=(cos(theta)*u + sin(theta)*v)^d evaluated at z=H*x, z=tan(theta/2)
        num=mul(pw([u,2*v*H,-u*H*H],d),pw([1,0,H*H],4-d))
        assert len(num)<=9
        assert sum(c*b*mom(k+j) for k,c in enumerate(num) for j,b in enumerate(K))==u**d
        nword+=1
# Dynamic measures with history-dependent probabilities; no mistaken independence.
q=F(1,5)
checks=0
for n in range(1,12):
    tot=F(0);low=F(0)
    for path in product(range(2),repeat=n):
        prob=F(1);hist=1
        for x in path:
            p=q+(1-q)*F(hist%11,12)
            prob*=p if x else 1-p
            hist=2*hist+x
        tot+=prob*F(1,2)**sum(path)
        if 4*sum(path)<=n*q:low+=prob
    assert tot<=(1-q/2)**n
    assert low<=tot*(2**int(n*q/4))
    checks+=2
# One private first-direction edge per even-even anchored 12-plaquette, full periodic cut.
for N in [4,6,8,10,12]:
    allfaces=[]
    for x in range(0,N,2):
      for y in range(0,N,2):
       for z in range(N):
        allfaces.append({(0,x,y,z),(1,(x+1)%N,y,z),(0,x,(y+1)%N,z),(1,x,y,z)})
    assert len(set.union(*allfaces))==4*len(allfaces)
    assert len(allfaces)==N**3//4
print(f'{len(K)} exact reproducer moments; {nword} exact quaternion chart polynomials; {checks} adaptive packing inequalities; 5 periodic matchings. No physical sampling.')
