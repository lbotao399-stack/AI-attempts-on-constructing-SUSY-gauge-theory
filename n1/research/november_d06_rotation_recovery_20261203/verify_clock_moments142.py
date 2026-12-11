"""Exact finite tests for R142's actual source-tail clock comparison.
Not physical Wilson data: the finite rare measures/DFTs check the algebra.
The authentic source pins are the physical inputs of the analytic proof.
"""
from fractions import Fraction as F
from hashlib import sha1
from itertools import product
from math import factorial
from pathlib import Path

here = Path(__file__).resolve().parent
scope = Path("n1/research/november_d06_rotation_recovery_20261203")
root = here.parents[2] if here.name == scope.name else here.parent / "r142_leads/replay_repo"
pins = {
 "clip_entropy134.md":"910b34a068585baa255d1135b4571d86ac7204f4",
 "collective134.md":"97ad7d945335f44be0571344c4142ff9559f9e96",
 "capped_source_trace135.md":"754a39db6bee776b6476764634c341c3329efa33",
 "hodge139.md":"7951a9720f66e1c92a2437038609ba90fe35262b",
 "good_domain141.md":"bbcd78327307c00b1669b5a4bc9eeeb2e4fec4d0",
 "good_review141.md":"6d73c0da2e392b5015241bb78a0f1bc83ab5fb9d",
 "near_angular_window.md":"42dd68ec970da91dcce4d638c9515416465b43cd",
 "hodge140.md":"14ef665f9fa9043de0063f0fdf6adea6184abf99"
}
for n,h in pins.items():
    b=(root/scope/n).read_bytes()
    assert sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()==h,n

# True submarginals of potentially completely correlated exit events.
# Tail states can contain ALL the event mass; no independence assumption.
cases=0
for n in (2,3,5):
 for seed in range(1,7):
  mu=[F(i+seed,sum(j+seed for j in range(n))) for i in range(n)]
  raw=[F((i*i+3*seed*i)%9-4) for i in range(n)]
  g=[x-sum(p*x for p,x in zip(mu,raw)) for x in raw]
  # independent pair law here only to generate a dominating pair base;
  # exit flags below depend on BOTH endpoints and are arbitrary signed-score correlated.
  for cutoff in (F(1,4),F(1),F(2),F(5)):
   for flag in range(4):
    W=[[mu[i]*mu[j]*F((i+2*j+seed+flag)%4,3) for j in range(n)] for i in range(n)]
    left=[sum(row) for row in W]
    right=[sum(row[j] for row in W) for j in range(n)]
    d=sum(left)
    tail=sum(p*x*x for p,x in zip(mu,g) if x*x>cutoff*cutoff)
    assert all(F(0)<=a<=p and F(0)<=b<=p for a,b,p in zip(left,right,mu))
    for m in (left,right):
        assert sum(x*x*p for p,x in zip(m,g))<=cutoff*cutoff*d+tail
    pair=sum(W[i][j]*g[i]*g[j] for i in range(n) for j in range(n))
    assert abs(pair)<=cutoff*cutoff*d+tail
    cases+=1
    # Conditional mean repair on genuine proper conditioning.
    good=[i for i in range(n) if (i+flag)%n!=0]
    r=1-sum(mu[i] for i in good)
    if r<1:
        gm=sum(mu[i]*g[i] for i in good)/(1-r)
        bad_second=sum(mu[i]*g[i]*g[i] for i in range(n) if i not in good)
        assert gm*gm<=r*bad_second/(1-r)**2
        assert bad_second<=cutoff**2*r+tail

# Exact normalized DFT pairing using Gaussian rational arithmetic.
def cmul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def csum(xs):
    x=y=F(0)
    for a,b in xs: x+=a;y+=b
    return (x,y)
def smul(x,a): return (x*a[0],x*a[1])
def phase(k,x,N):
    p=(-sum(u*v for u,v in zip(k,x))*4//N)%4
    return ((1,0),(0,1),(-1,0),(0,-1))[p]
dft_cases=0
for N,dim in ((2,4),(4,2)):
  grid=list(product(range(N),repeat=dim)); V=len(grid)
  for seed in range(1,9):
    C={h:F((sum((i+1)*v for i,v in enumerate(h))+seed)%7-3) for h in grid}
    psi={h:F((sum((i+2)*v*v for i,v in enumerate(h))+2*seed)%11-5,seed) for h in grid}
    Chat={k:csum(smul(C[h],phase(k,h,N)) for h in grid) for k in grid}
    psihat={k:smul(F(1,V),csum(smul(psi[h],phase(k,h,N)) for h in grid)) for k in grid}
    rhs=csum(cmul(Chat[k], psihat[tuple((-x)%N for x in k)]) for k in grid)
    assert rhs==(sum(C[h]*psi[h] for h in grid),0)
    dft_cases+=1

# Exact normalized Gamma/resolvent and calendar arithmetic, after integration of monomials.
gamma_cases=0
for j in range(1,21):
 for lam,energy in product((F(1,7),F(1,2),F(7)),(F(0),F(1,9),F(2))):
    assert lam**j/F(factorial(j-1))*F(factorial(j-1))/(lam+energy)**j==(lam/(lam+energy))**j
    gamma_cases+=1
prices=0
for N in (4,7,16,128):
  for q in (1,2): # a^-2=N^q, joint vs fixed
    for T in (1,N,N**2,N**(17 if q==2 else 18)):
      assert F(N**q*N**4*T,N**24)==F(T,N**(20-q))
      prices+=1
    assert F(N**q*N**4*N**2,N**24)==F(1,N**(18-q))
    for r in (1,2,N):
      a=F(1,N) if q==2 else F(1,1) # separate exact quartic rescaling guard
      if a*r<=1: assert a*a*r**4<=1/(a*a)
print("PASS",len(pins),"actual pins;",cases,"rare correlated submeasures;",dft_cases,
      "exact normalized DFT pairings;",gamma_cases,"Gamma atom identities;",prices,"physical prices")
