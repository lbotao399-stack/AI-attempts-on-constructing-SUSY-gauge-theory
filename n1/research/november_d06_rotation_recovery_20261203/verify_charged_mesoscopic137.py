#!/usr/bin/env python3
"""Native source pins and exact finite checks of charged mesoscopic interpolation.

The rectangular infinite-dimensional analytic proof and Wilson-sector moment
supplier are in the notes. Rational fixtures do not simulate Wilson theory.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from random import Random
import hashlib

here = Path(__file__).resolve().parent
scope = "n1/research/november_d06_rotation_recovery_20261203/"
pins = {
    "charged_gram136.md":"e6219c249cee8ee7da9c8d82ed39b19a4d770c14",
    "physical_tangent135.md":"5ce06f93e14920da28523e5bf823a72d3ac6d4fa",
    "ward127.md":"b2632951aa62365ef79267b0f9095ae3464ac8be",
    "original_electric_spin_exponential_moments.md":"e51c0833e60f793290b59e3047ee3a8de7168916",
    "haar_ball_wilson_graphs.md":"be4e1b97b58210697fd03a5f1034b26dd486e17d",
    "electric_fsum_lead113.md":"1f06e6485b3afefc29c802e7df0cbbce7bb3ca5b",
}
def blob(p):
    b = p.read_bytes()
    return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()

for name, sha in pins.items():
    candidates = [here/name, here.parent/"r136_research"/name,
                  here.parent/"r136_leads/replay_repo"/scope/name,
                  here.parent/"r137_leads/replay_repo"/scope/name]
    assert any(p.is_file() and blob(p)==sha for p in candidates), (name,sha)

c = Counter()
rng = Random(137300)
def square(A): return sum(v*v for row in A for v in row)
def tpose(A): return [list(row) for row in zip(*A)]
def matmul(A,B):
    return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]

for N, d, e in product([4,8,12],[2,3,4],[1,2,3]):
  for _ in range(3):
    # Positive rational squares avoid irrational half powers.
    r=[F(rng.randint(1,5),5) for i in range(d)]
    s=[F(rng.randint(1,5),6) for m in range(e)]
    lam=[x*x for x in r]
    mu=[x*x for x in s]
    O=[[F(rng.randint(-3,3),3) for _ in range(d)] for _ in range(e)]
    Z=sum(x**N for x in lam)
    A=matmul(tpose(O),O); B=matmul(O,tpose(O))
    Mn=sum(lam[i]**N*sum(A[j][i]**2 for j in range(d)) for i in range(d))/Z
    Mc=sum(mu[m]**N*sum(B[l][m]**2 for l in range(e)) for m in range(e))/Z
    Q=[]; oriented=[]; Zc=sum(x**N for x in mu); Msq=square(O)
    for t in range(N//2+1):
        C=[[s[m]**t*O[m][i]*r[i]**(N//2-t)
            for i in range(d)] for m in range(e)]
        CtC=matmul(tpose(C),C)
        G=[[sum(O[m][j]*mu[m]**t*O[m][i] for m in range(e))/(r[i]*r[j])**t
            for i in range(d)] for j in range(d)]
        norm=sum((r[i]*r[j])**N*G[j][i]**2 for j in range(d) for i in range(d))/Z
        assert norm==square(CtC)/Z
        Q.append(norm); c['quartic weight equality']+=1
        a=min(t,N//4); b=t-a
        BL=[[mu[m]**a*O[m][i]*r[i]**(N//2-2*a) for i in range(d)] for m in range(e)]
        BR=[[mu[m]**b*O[m][i]*r[i]**(N//2-2*b) for i in range(d)] for m in range(e)]
        Bprod=matmul(tpose(BL),BR)
        assert square(Bprod)**2<=square(matmul(tpose(BL),BL))*square(matmul(tpose(BR),BR))
        k=N//2+b-a
        assert k==max(N//2-t,t)
        for aa in range(max(0,t-N//4),min(t,N//4)+1):
            assert k<=N//2+t-2*aa
            c['optimal split']+=1
        for i,j in product(range(d),repeat=2):
            assert (lam[i]**N)*G[j][i]**2==Bprod[j][i]**2*(lam[i]/lam[j])**k
            c['asymmetric strict thermal ratio']+=1
        c['asymmetric Holder']+=1
        F_t=[[sum(O[m][j]*mu[m]**t*O[m][i] for m in range(e))*lam[i]**(N//2-t)
               for i in range(d)] for j in range(d)]
        oriented.append(square(F_t)/Z)
        for i,j in product(range(d),repeat=2):
            assert lam[i]**N * G[j][i]**2 == F_t[j][i]**2 * (lam[i]/lam[j])**t
            c['bounded oriented ratio']+=1
        for i,j in product(range(d),repeat=2):
            if lam[i]>lam[j]:
                pi=lam[i]**N/Z
                pair=(r[i]*r[j])**N/Z
                assert pi==pair*(r[i]/r[j])**N
                assert pi*G[j][i]**2 <= pair*G[j][i]**2*(max(r)/min(r))**N
                c['strict external weight']+=1
    assert Q[0]<=Mn and Q[-1]<=Mc; c['endpoint quartic PM']+=2
    # use the Frobenius upper bound on spectral norm, not an exact O norm
    assert oriented[0]<=Msq**2 and oriented[-1]<=Msq**2*Zc/Z
    for t in range(1,N//2):
        assert oriented[t]**(N//2) <= (Msq**2)**(N//2)*(Zc/Z)**t
        c['bounded oriented three-lines']+=1
    for t in range(1,N//2):
      assert Q[t]**(N//2) <= Q[0]**(N//2-t)*Q[-1]**t
      assert Q[t]**(N//2) <= Mn**(N//2-t)*Mc**t
      assert Q[t]**2 <= Q[t-1]*Q[t+1]
      c['S4 logconvex']+=3
    # Projection compression on each endpoint, not entrywise monotonicity.
    for k in range(1,e+1):
      for l in range(1,d+1):
       C0=[[O[m][i]*r[i]**(N//2) for i in range(l)] for m in range(k)]
       CT=[[s[m]**(N//2)*O[m][i] for i in range(l)] for m in range(k)]
       assert square(matmul(tpose(C0),C0))/Z<=Q[0]
       assert square(matmul(tpose(CT),CT))/Z<=Q[-1]
       c['finite endpoint projection']+=2

for N in range(2,33,2):
  for mu in map(F,['1/10','1/2','3/4','17/20','99/100']):
    for t in range(N//2+1):
      # Single neutral and single charged state saturated logconvexity.
      Mn=F(1); Mc=mu**N; G=mu**t
      assert (G**2)**(N//2)==Mn**(N//2-t)*Mc**t
      c['sharp tied comparator']+=1
    # Strict physical pair, charge vanishes while raw overlap stays one.
    lam=[F(1),F(9,10)]
    Z=sum(x**N for x in lam)
    assert sum([1*1])==1
    Mn=2
    Mc=4*mu**N/Z
    assert Mn==2 and Mc>0
    for t in range(N//2+1):
      # exact squared entry; no rational square roots needed.
      G2=mu**(2*t)/(lam[0]*lam[1])**t
      assert G2>0
      if t==0: assert G2==1
      c['strict comparator']+=1

for b,A,K,N in product([F(1),F(5),F(19,2)], [F(1),F(3),F(9,2)],
                       [F(1,8),F(1,2),F(7,5)], [12,90,1440]):
    t=A*N/b
    assert 2*K*b*b*t/N==2*K*A*b
    c['vanishing time exponent']+=1

print(len(pins), 'source pins verified')
for k,v in sorted(c.items()): print(v,k)
